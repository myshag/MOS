(*@ module: ParseDecl
    kind: lib
    purpose: Разбор описаний, процедур, импорта и модуля Оберона-К в дерево.
    note: Разбор останавливается на первой ошибке (PState.Failed). Описания const, type и var
      дают по одному узлу на имя в общем списке c1 модуля (или c2 процедуры) в порядке текста,
      вперемешку с узлами NAnnot; порядок разделов проверяет линтер, а не разбор. Вложенные
      процедуры, методы (получатель), псевдонимы импорта и метка экспорта минус не входят в
      подмножество и отвергаются. Опережающее описание procedure ^ даёт NForward. Имя после
      end проверяется на совпадение с именем модуля или процедуры. Аннотации перед module --
      список в c3 узла модуля. После точки модуля допускается только конец текста.
*)
module ParseDecl;

import Ast, ParseExpr, ParseStmt, ParseType, PState, Scan;

(*@ purpose: Разобрать имя с необязательным знаком экспорта и вернуть строку имени, позицию
      и признак экспорта.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.Ident)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: (exp = 0) or (exp = 1)
    post 62: PState.Failed(p) or (str >= 0) & (line >= 1) & (col >= 1)
    modifies: p^, str, line, col, exp
    example: для текста "N*": exp = 1
*)
procedure Mark(p: PState.Parser; var str, line, col, exp: integer);
  var oldPos: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.Ident), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  str := PState.LexemeStr(p);
  exp := 0;
  PState.Next(p);
  if PState.Kind(p) = Scan.Times then exp := 1; PState.Next(p)
  elsif PState.Kind(p) = Scan.Minus then
    PState.Fail(p, "read-only export mark is not supported")
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert((exp = 0) or (exp = 1), 61);
  assert(PState.Failed(p) or (str >= 0) & (line >= 1) & (col >= 1), 62)
end Mark;

(*@ purpose: Проверить, что строки a и b пула дерева t совпадают.
    pre 20: t # nil
    pre 21: (a >= 0) & (a < Ast.StringCount(t))
    pre 22: (b >= 0) & (b < Ast.StringCount(t))
    post 60: ~(a = b) or result
    modifies: -
    example: две строки "M" с разными номерами совпадают
*)
procedure SameName(t: Ast.Tree; a, b: integer): boolean;
  var result: boolean; x, y: array Scan.MaxLexeme of char;
begin
  assert(t # nil, 20);
  assert((a >= 0) & (a < Ast.StringCount(t)), 21);
  assert((b >= 0) & (b < Ast.StringCount(t)), 22);
  result := a = b;
  if ~result & (Ast.StringLength(t, a) = Ast.StringLength(t, b))
      & (Ast.StringLength(t, a) < Scan.MaxLexeme) then
    Ast.GetString(t, a, x);
    Ast.GetString(t, b, y);
    result := x = y
  end;
  assert(~(a = b) or result, 60);
  return result
end SameName;

(*@ purpose: Принять имя после end и проверить, что оно равно строке name; вернуть строку
      принятого имени.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (name >= 0) & (name < Ast.StringCount(PState.Tree(p)))
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: (result = Ast.NoStr) = PState.Failed(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "M." и name = "M": результат -- строка M
*)
procedure EndName(p: PState.Parser; name: integer): integer;
  var result, oldPos, str: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (name >= 0) & (name < Ast.StringCount(PState.Tree(p))), 21);
  oldPos := PState.Position(p);
  result := Ast.NoStr;
  if PState.Kind(p) # Scan.Ident then PState.Fail(p, "name expected after end")
  else
    str := PState.LexemeStr(p);
    if ~PState.Failed(p) & ~SameName(PState.Tree(p), name, str) then
      PState.Fail(p, "name after end does not match")
    else result := str
    end;
    PState.Next(p);
    if PState.Failed(p) then result := Ast.NoStr end
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert((result = Ast.NoStr) = PState.Failed(p), 61);
  return result
end EndName;

(*@ purpose: Разобрать описание константы: имя, =, выражение.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.Ident)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NConstDecl)
    modifies: p^, PState.Tree(p)^
    example: для текста "N* = 10": NConstDecl с экспортом
*)
procedure ConstDecl(p: PState.Parser): integer;
  var result, oldPos, str, line, col, exp, e: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.Ident), 21);
  oldPos := PState.Position(p);
  Mark(p, str, line, col, exp);
  PState.Expect(p, Scan.Eql, "= expected");
  e := ParseExpr.Expr(p);
  result := PState.Mk(p, Ast.NConstDecl, line, col);
  if result # Ast.NoNode then
    Ast.SetStr(PState.Tree(p), result, str);
    Ast.SetVal(PState.Tree(p), result, exp);
    Ast.SetChild(PState.Tree(p), result, 0, e)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NConstDecl), 61);
  return result
end ConstDecl;

(*@ purpose: Разобрать описание типа: имя, =, тип.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.Ident)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NTypeDecl)
    modifies: p^, PState.Tree(p)^
    example: для текста "T = record end": NTypeDecl
*)
procedure TypeDecl(p: PState.Parser): integer;
  var result, oldPos, str, line, col, exp, ty: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.Ident), 21);
  oldPos := PState.Position(p);
  Mark(p, str, line, col, exp);
  PState.Expect(p, Scan.Eql, "= expected");
  ty := ParseType.Type(p);
  result := PState.Mk(p, Ast.NTypeDecl, line, col);
  if result # Ast.NoNode then
    Ast.SetStr(PState.Tree(p), result, str);
    Ast.SetVal(PState.Tree(p), result, exp);
    Ast.SetChild(PState.Tree(p), result, 0, ty)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NTypeDecl), 61);
  return result
end TypeDecl;

(*@ purpose: Разобрать описания раздела после слова const, type или var, каждое с точкой с
      запятой, и дописать узлы вида kind (и аннотации) в конец списка (first, last). Первое
      описание раздела получает endLine = 1 (начало раздела) -- для проверки L-12.
    pre 20: p # nil
    pre 21: (kind = Ast.NConstDecl) or (kind = Ast.NTypeDecl) or (kind = Ast.NVarDecl)
    pre 22: (first = Ast.NoNode) = (last = Ast.NoNode)
    pre 23: (last = Ast.NoNode) or Ast.IsNode(PState.Tree(p), last)
    post 60: (first = Ast.NoNode) = (last = Ast.NoNode)
    modifies: p^, first, last, PState.Tree(p)^
    example: для текста "a, b: T; c: U;" и NVarDecl: три узла
*)
procedure Section(p: PState.Parser; kind: integer; var first, last: integer);
  var n: integer;
begin
  assert(p # nil, 20);
  assert((kind = Ast.NConstDecl) or (kind = Ast.NTypeDecl) or (kind = Ast.NVarDecl), 21);
  assert((first = Ast.NoNode) = (last = Ast.NoNode), 22);
  assert((last = Ast.NoNode) or Ast.IsNode(PState.Tree(p), last), 23);
  ParseStmt.AppendAnnots(p, first, last);
  n := last;
  (*@ invariant -: first и last -- начало и конец списка уже разобранных описаний
      variant: PState.Remaining(p)
  *)
  while PState.Kind(p) = Scan.Ident do
    if kind = Ast.NVarDecl then ParseType.Group(p, kind, 0, first, last)
    elsif kind = Ast.NConstDecl then PState.Link(p, first, last, ConstDecl(p))
    else PState.Link(p, first, last, TypeDecl(p))
    end;
    PState.Expect(p, Scan.Semicolon, "semicolon expected");
    ParseStmt.AppendAnnots(p, first, last)
  end;
  if n = Ast.NoNode then n := first
  elsif ~PState.Failed(p) then n := Ast.Next(PState.Tree(p), n)
  end;
  (*@ invariant -: среди узлов от прежнего конца списка до n нет описаний вида kind
      variant: Ast.Count(PState.Tree(p)) - n
  *)
  while ~PState.Failed(p) & (n # Ast.NoNode) & (Ast.Kind(PState.Tree(p), n) # kind) do
    n := Ast.Next(PState.Tree(p), n)
  end;
  if ~PState.Failed(p) & (n # Ast.NoNode) then Ast.SetEndLine(PState.Tree(p), n, 1) end;
  assert((first = Ast.NoNode) = (last = Ast.NoNode), 60)
end Section;

(*@ purpose: Разобрать локальные описания процедуры: разделы const, type и var; вложенная
      процедура -- ошибка.
    pre 20: p # nil
    post 60: PState.Failed(p) or (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста "var i: integer;": один NVarDecl
*)
procedure LocalDecls(p: PState.Parser): integer;
  var result, first, last, k: integer;
begin
  assert(p # nil, 20);
  first := Ast.NoNode; last := Ast.NoNode;
  ParseStmt.AppendAnnots(p, first, last);
  k := PState.Kind(p);
  (*@ invariant -: first и last -- начало и конец списка уже разобранных описаний
      variant: PState.Remaining(p)
  *)
  while (k = Scan.KwConst) or (k = Scan.KwType) or (k = Scan.KwVar) do
    PState.Next(p);
    if k = Scan.KwConst then Section(p, Ast.NConstDecl, first, last)
    elsif k = Scan.KwType then Section(p, Ast.NTypeDecl, first, last)
    else Section(p, Ast.NVarDecl, first, last)
    end;
    k := PState.Kind(p)
  end;
  if k = Scan.KwProcedure then PState.Fail(p, "nested procedures are not supported") end;
  result := first;
  assert(PState.Failed(p) or (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result), 60);
  return result
end LocalDecls;

(*@ purpose: Разобрать описание процедуры или опережающее описание procedure ^ (без получателя).
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwProcedure)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NProcDecl)
      or (Ast.Kind(PState.Tree(p), result) = Ast.NForward)
    modifies: p^, PState.Tree(p)^
    example: для текста "procedure P; end P": NProcDecl с пустым телом
*)
procedure ProcDecl(p: PState.Parser): integer;
  var result, oldPos, line, col, nline, ncol, str, exp, params, res: integer;
    locals, body, endStr, endLine: integer; fwd: boolean;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwProcedure), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  fwd := PState.Accept(p, Scan.Caret);
  str := Ast.NoStr; exp := 0; nline := 1; ncol := 1;
  params := Ast.NoNode; res := Ast.NoNode; locals := Ast.NoNode; body := Ast.NoNode;
  if PState.Kind(p) = Scan.LParen then PState.Fail(p, "methods are not supported")
  elsif PState.Kind(p) # Scan.Ident then PState.Fail(p, "identifier expected")
  else Mark(p, str, nline, ncol, exp)
  end;
  ParseType.FormalPars(p, params, res);
  if fwd then
    result := PState.Mk(p, Ast.NForward, line, col)
  else
    PState.Expect(p, Scan.Semicolon, "semicolon expected");
    locals := LocalDecls(p);
    if PState.Accept(p, Scan.KwBegin) then body := ParseStmt.Seq(p) end;
    endLine := PState.Line(p);
    PState.Expect(p, Scan.KwEnd, "end expected");
    endStr := EndName(p, str);
    result := PState.Mk(p, Ast.NProcDecl, line, col);
    if result # Ast.NoNode then Ast.SetEndLine(PState.Tree(p), result, endLine) end
  end;
  if result # Ast.NoNode then
    Ast.SetStr(PState.Tree(p), result, str);
    Ast.SetVal(PState.Tree(p), result, exp);
    Ast.SetChild(PState.Tree(p), result, 0, params);
    Ast.SetChild(PState.Tree(p), result, 1, res);
    Ast.SetChild(PState.Tree(p), result, 2, locals);
    Ast.SetChild(PState.Tree(p), result, 3, body)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NProcDecl)
    or (Ast.Kind(PState.Tree(p), result) = Ast.NForward), 61);
  return result
end ProcDecl;

(*@ purpose: Разобрать описания уровня модуля: разделы const, type, var и процедуры;
      результат -- первый узел списка или NoNode.
    pre 20: p # nil
    post 60: PState.Failed(p) or (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста "var x: integer; procedure P; end P;": NVarDecl и NProcDecl
*)
procedure Decls*(p: PState.Parser): integer;
  var result, first, last, k, n: integer;
begin
  assert(p # nil, 20);
  first := Ast.NoNode; last := Ast.NoNode;
  ParseStmt.AppendAnnots(p, first, last);
  k := PState.Kind(p);
  (*@ invariant -: first и last -- начало и конец списка уже разобранных описаний
      variant: PState.Remaining(p)
  *)
  while (k = Scan.KwConst) or (k = Scan.KwType) or (k = Scan.KwVar)
      or (k = Scan.KwProcedure) do
    if k = Scan.KwProcedure then
      n := ProcDecl(p);
      PState.Link(p, first, last, n);
      PState.Expect(p, Scan.Semicolon, "semicolon expected");
      ParseStmt.AppendAnnots(p, first, last)
    else
      PState.Next(p);
      if k = Scan.KwConst then Section(p, Ast.NConstDecl, first, last)
      elsif k = Scan.KwType then Section(p, Ast.NTypeDecl, first, last)
      else Section(p, Ast.NVarDecl, first, last)
      end
    end;
    k := PState.Kind(p)
  end;
  result := first;
  assert(PState.Failed(p) or (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result), 60);
  return result
end Decls;

(*@ purpose: Разобрать один импортируемый модуль; псевдоним отвергается.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.Ident)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NImport)
    modifies: p^, PState.Tree(p)^
    example: для текста "Out": NImport с именем Out
*)
procedure ImportOne(p: PState.Parser): integer;
  var result, oldPos, line, col, str: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.Ident), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  str := PState.LexemeStr(p);
  PState.Next(p);
  if PState.Kind(p) = Scan.Becomes then
    PState.Fail(p, "import aliases are not supported")
  end;
  result := PState.Mk(p, Ast.NImport, line, col);
  if result # Ast.NoNode then Ast.SetStr(PState.Tree(p), result, str) end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NImport), 61);
  return result
end ImportOne;

(*@ purpose: Разобрать необязательный список import ... ;.
    pre 20: p # nil
    post 60: PState.Failed(p) or (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста "import Out, Strings;": два NImport
*)
procedure Imports*(p: PState.Parser): integer;
  var result, first, last: integer;
begin
  assert(p # nil, 20);
  first := Ast.NoNode; last := Ast.NoNode;
  if PState.Accept(p, Scan.KwImport) then
    (*@ invariant -: first и last -- начало и конец списка уже разобранных импортов
        variant: PState.Remaining(p)
    *)
    repeat
      if PState.Kind(p) = Scan.Ident then PState.Link(p, first, last, ImportOne(p))
      else PState.Fail(p, "identifier expected")
      end
    until ~PState.Accept(p, Scan.Comma);
    PState.Expect(p, Scan.Semicolon, "semicolon expected")
  end;
  result := first;
  assert(PState.Failed(p) or (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result), 60);
  return result
end Imports;

(*@ purpose: Разобрать модуль целиком до конца текста.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NModule)
    modifies: p^, PState.Tree(p)^
    example: для текста "module M; end M.": NModule без описаний
*)
procedure Module*(p: PState.Parser): integer;
  var result, oldPos, line, col, name, endStr, hf, hl, imports, decls, body: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  hf := Ast.NoNode; hl := Ast.NoNode;
  ParseStmt.AppendAnnots(p, hf, hl);
  line := PState.Line(p); col := PState.Col(p);
  PState.Expect(p, Scan.KwModule, "module expected");
  name := Ast.NoStr;
  if PState.Kind(p) = Scan.Ident then
    name := PState.LexemeStr(p);
    PState.Next(p)
  else PState.Fail(p, "module name expected")
  end;
  PState.Expect(p, Scan.Semicolon, "semicolon expected");
  imports := Imports(p);
  decls := Decls(p);
  body := Ast.NoNode;
  if PState.Accept(p, Scan.KwBegin) then body := ParseStmt.Seq(p) end;
  PState.Expect(p, Scan.KwEnd, "end expected");
  endStr := EndName(p, name);
  PState.Expect(p, Scan.Dot, "dot expected");
  if ~PState.Failed(p) & ((PState.Kind(p) # Scan.Eof) or (PState.PendingCount(p) > 0)) then
    PState.Fail(p, "text after the end of the module")
  end;
  result := PState.Mk(p, Ast.NModule, line, col);
  if result # Ast.NoNode then
    Ast.SetStr(PState.Tree(p), result, name);
    Ast.SetVal(PState.Tree(p), result, endStr);
    Ast.SetChild(PState.Tree(p), result, 0, imports);
    Ast.SetChild(PState.Tree(p), result, 1, decls);
    Ast.SetChild(PState.Tree(p), result, 2, body);
    Ast.SetChild(PState.Tree(p), result, 3, hf)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NModule), 61);
  return result
end Module;

end ParseDecl.
