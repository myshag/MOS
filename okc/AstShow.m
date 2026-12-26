(*@ module: AstShow
    kind: lib
    purpose: Текстовое представление узла дерева в виде S-выражения для тестов и отладки.
    note: Формат: идентификатор -- имя (с квалификатором M.name); число -- цифры; знак -- #код;
      строка -- в двойных кавычках; составной узел -- (знак дети...); списки печатаются
      подряд. Отсутствующий дочерний узел не печатается; элемент списка с номером не меньше
      номера родителя печатается как ?. Узлы видов, не описанных здесь, печатаются как
      (kN дети...), где N -- вид. Типы: (array длины... элемент), (record поля...),
      (pointer база), (proc параметры... результат); поле -- (field имя типа) с * у
      экспортируемого; параметр -- (param имя тип) или (var имя тип).
*)
module AstShow;

import Ast, Scan, Strings;

const
  NameBuf = 256;

(*@ purpose: Дописать x в конец s с усечением до размера s.
    pre 20: Strings.Length(s) < len(s)
    post 60: Strings.Length(s) < len(s)
    modifies: s
*)
procedure Put(var s: array of char; x: array of char);
  var slen, i: integer;
begin
  assert(Strings.Length(s) < len(s), 20);
  slen := Strings.Length(s); i := 0;
  (*@ invariant -: s содержит прежнее содержимое и x[0..i), slen + i < len(s)
      variant: len(s) - slen - i
  *)
  while (slen + i < len(s) - 1) & (i < len(x)) & (x[i] # 0X) do
    s[slen + i] := x[i]; inc(i)
  end;
  s[slen + i] := 0X;
  assert(Strings.Length(s) < len(s), 60)
end Put;

(*@ purpose: Дописать десятичную запись v в конец s.
    pre 20: Strings.Length(s) < len(s)
    modifies: s
*)
procedure PutInt(var s: array of char; v: longint);
  var digits: array 24 of char; i: integer; one: array 2 of char;
begin
  assert(Strings.Length(s) < len(s), 20);
  if v < 0 then
    Put(s, "-");
    if v = min(longint) then Put(s, "?"); v := 0 else v := -v end
  end;
  i := 0;
  (*@ invariant -: digits[0..i) -- младшие цифры v, разделённого на 10 i раз
      variant: v
  *)
  repeat
    digits[i] := chr(ord("0") + short(v mod 10)); inc(i); v := v div 10
  until v = 0;
  one[1] := 0X;
  (*@ invariant -: напечатаны старшие цифры digits[i..]
      variant: i
  *)
  while i > 0 do dec(i); one[0] := digits[i]; Put(s, one) end
end PutInt;

(*@ purpose: Дописать строку номер i пула дерева или ?, если её нет или она слишком длинная.
    pre 20: t # nil
    pre 21: Strings.Length(s) < len(s)
    modifies: s
*)
procedure PutStr(t: Ast.Tree; i: integer; var s: array of char);
  var buf: array NameBuf of char;
begin
  assert(t # nil, 20);
  assert(Strings.Length(s) < len(s), 21);
  if (i >= 0) & (i < Ast.StringCount(t)) & (Ast.StringLength(t, i) < NameBuf) then
    Ast.GetString(t, i, buf); Put(s, buf)
  else
    Put(s, "?")
  end
end PutStr;

(*@ purpose: Дописать запись знака операции op (вид лексемы Scan).
    pre 20: Strings.Length(s) < len(s)
    modifies: s
*)
procedure PutOp(op: integer; var s: array of char);
begin
  assert(Strings.Length(s) < len(s), 20);
  case op of
    Scan.Plus: Put(s, "+")
  | Scan.Minus: Put(s, "-")
  | Scan.Times: Put(s, "*")
  | Scan.Slash: Put(s, "/")
  | Scan.Tilde: Put(s, "~")
  | Scan.And: Put(s, "&")
  | Scan.Eql: Put(s, "=")
  | Scan.Neq: Put(s, "#")
  | Scan.Lss: Put(s, "<")
  | Scan.Leq: Put(s, "<=")
  | Scan.Gtr: Put(s, ">")
  | Scan.Geq: Put(s, ">=")
  | Scan.KwDiv: Put(s, "div")
  | Scan.KwMod: Put(s, "mod")
  | Scan.KwOr: Put(s, "or")
  | Scan.KwIn: Put(s, "in")
  | Scan.KwIs: Put(s, "is")
  else Put(s, "?op")
  end
end PutOp;

(*@ purpose: Открывающая часть составного узла: скобка и заголовок h.
    pre 20: Strings.Length(s) < len(s)
    modifies: s
*)
procedure Open(var s: array of char; h: array of char);
begin
  assert(Strings.Length(s) < len(s), 20);
  Put(s, "("); Put(s, h)
end Open;

(*@ purpose: Дописать пробел, имя узла n и знак * у экспортируемого поля.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    pre 22: Strings.Length(s) < len(s)
    modifies: s
*)
procedure PutName(t: Ast.Tree; n: integer; var s: array of char);
  var k: integer;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  assert(Strings.Length(s) < len(s), 22);
  Put(s, " "); PutStr(t, Ast.Str(t, n), s);
  k := Ast.Kind(t, n);
  if ((k = Ast.NField) or (k = Ast.NConstDecl) or (k = Ast.NTypeDecl) or (k = Ast.NVarDecl)
      or (k = Ast.NProcDecl) or (k = Ast.NForward)) & (Ast.Val(t, n) = 1) then
    Put(s, "*")
  end
end PutName;

(*@ purpose: Заголовок узлов процессов и каналов, аннотации и неизвестных видов (продолжение
      Head).
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    pre 22: Strings.Length(s) < len(s)
    modifies: s
*)
procedure HeadExt(t: Ast.Tree; n, k: integer; var s: array of char);
  var v: longint;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  assert(Strings.Length(s) < len(s), 22);
  v := Ast.Val(t, n);
  if k = Ast.NContractType then Open(s, "contract")
  elsif (k = Ast.NMessage) & (v = 1) then Open(s, "server")
  elsif k = Ast.NMessage then Open(s, "client")
  elsif (k = Ast.NState) & (v = 1) then Open(s, "rest"); PutName(t, n, s)
  elsif k = Ast.NState then Open(s, "state"); PutName(t, n, s)
  elsif k = Ast.NTransition then Open(s, "->")
  elsif (k = Ast.NEndpointType) & (v = 1) then Open(s, "server-of")
  elsif k = Ast.NEndpointType then Open(s, "client-of")
  elsif k = Ast.NSpawn then Open(s, "spawn")
  elsif k = Ast.NSelectStmt then Open(s, "select")
  elsif k = Ast.NAlt then Open(s, "alt")
  elsif k = Ast.NAnnot then
    Open(s, "@"); Put(s, ' "'); PutStr(t, Ast.Str(t, n), s); Put(s, '"')
  else Open(s, "k"); PutInt(s, k)
  end
end HeadExt;

(*@ purpose: Дописать открывающую скобку и заголовок составного узла n вида k.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    pre 22: Strings.Length(s) < len(s)
    modifies: s
*)
procedure Head(t: Ast.Tree; n, k: integer; var s: array of char);
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  assert(Strings.Length(s) < len(s), 22);
  if (k = Ast.NUnary) or (k = Ast.NBinary) then
    Open(s, ""); PutOp(short(Ast.Val(t, n)), s)
  elsif k = Ast.NSet then Open(s, "set")
  elsif (k = Ast.NElement) or (k = Ast.NRange) then Open(s, "..")
  elsif k = Ast.NSelect then Open(s, ".")
  elsif k = Ast.NIndex then Open(s, "[]")
  elsif k = Ast.NDeref then Open(s, "^")
  elsif k = Ast.NCall then Open(s, "call")
  elsif k = Ast.NArrayType then Open(s, "array")
  elsif k = Ast.NRecordType then Open(s, "record")
  elsif (k = Ast.NPointerType) & (Ast.Val(t, n) = 1) then Open(s, "linear")
  elsif k = Ast.NPointerType then Open(s, "pointer")
  elsif k = Ast.NProcType then Open(s, "proc")
  elsif k = Ast.NField then Open(s, "field"); PutName(t, n, s)
  elsif (k = Ast.NParam) & (Ast.Val(t, n) = 1) then Open(s, "var"); PutName(t, n, s)
  elsif k = Ast.NParam then Open(s, "param"); PutName(t, n, s)
  elsif k = Ast.NAssign then Open(s, ":=")
  elsif (k = Ast.NCallStmt) & (Ast.Val(t, n) = 1) then Open(s, "do()")
  elsif k = Ast.NCallStmt then Open(s, "do")
  elsif k = Ast.NIf then Open(s, "if")
  elsif k = Ast.NCase then Open(s, "case")
  elsif k = Ast.NArm then Open(s, "arm")
  elsif k = Ast.NWhile then Open(s, "while")
  elsif k = Ast.NRepeat then Open(s, "repeat")
  elsif k = Ast.NFor then Open(s, "for"); PutName(t, n, s)
  elsif k = Ast.NModule then Open(s, "module"); PutName(t, n, s)
  elsif k = Ast.NImport then Open(s, "import"); PutName(t, n, s)
  elsif k = Ast.NConstDecl then Open(s, "const"); PutName(t, n, s)
  elsif k = Ast.NTypeDecl then Open(s, "type"); PutName(t, n, s)
  elsif k = Ast.NVarDecl then Open(s, "vdecl"); PutName(t, n, s)
  elsif k = Ast.NProcDecl then Open(s, "procdecl"); PutName(t, n, s)
  elsif k = Ast.NForward then Open(s, "forward"); PutName(t, n, s)
  elsif k = Ast.NReturn then Open(s, "return")
  else HeadExt(t, n, k, s)
  end
end Head;

(*@ purpose: Дописать представление узла n.
    pre 20: t # nil
    pre 21: Strings.Length(s) < len(s)
    variant: n
    modifies: s
*)
procedure ^ Show(t: Ast.Tree; n: integer; var s: array of char);

(*@ purpose: Дописать пробел и каждый элемент списка, начиная с first, как дочерний узел
      родителя parent; элемент с номером не меньше parent печатается как ?.
    pre 20: t # nil
    pre 21: Strings.Length(s) < len(s)
    pre 22: (first = Ast.NoNode) or Ast.IsNode(t, first)
    variant: parent
    modifies: s
*)
procedure List(t: Ast.Tree; parent, first: integer; var s: array of char);
  var m: integer;
begin
  assert(t # nil, 20);
  assert(Strings.Length(s) < len(s), 21);
  assert((first = Ast.NoNode) or Ast.IsNode(t, first), 22);
  m := first;
  (*@ invariant -: напечатаны элементы списка до m
      variant: Ast.Count(t) - m
  *)
  while m # Ast.NoNode do
    Put(s, " ");
    if m < parent then Show(t, m, s) else Put(s, "?") end;
    m := Ast.Next(t, m)
  end
end List;

(*@ purpose: Вид обёртки списка в ячейке slot узла вида k: 0 -- нет, 1 -- (seq ...),
      2 -- (else ...) всегда; 3 -- (seq ...), 4 -- (imports ...), 5 -- (decls ...),
      6 -- (locals ...), 7 -- (body ...), 8 -- (header ...) только если список не пуст.
    post 60: (result >= 0) & (result <= 8)
    modifies: -
*)
procedure Wrap(k, slot: integer): integer;
  var result: integer;
begin
  result := 0;
  if ((k = Ast.NIf) & (slot = 1)) or ((k = Ast.NArm) & (slot = 1))
      or ((k = Ast.NWhile) & (slot = 1)) or ((k = Ast.NRepeat) & (slot = 0))
      or ((k = Ast.NFor) & (slot = 3)) or ((k = Ast.NAlt) & (slot = 2)) then result := 1
  elsif ((k = Ast.NCase) & (slot = 2)) or ((k = Ast.NSelectStmt) & (slot = 1)) then result := 2
  elsif (k = Ast.NIf) & (slot = 2) then result := 3
  elsif k = Ast.NModule then result := 4 + slot + slot div 2
  elsif (k = Ast.NProcDecl) & (slot = 2) then result := 6
  elsif (k = Ast.NProcDecl) & (slot = 3) then result := 7
  end;
  assert((result >= 0) & (result <= 8), 60);
  return result
end Wrap;

(*@ purpose: Дописать открывающую скобку и заголовок обёртки с кодом w из Wrap.
    pre 20: Strings.Length(s) < len(s)
    modifies: s
*)
procedure OpenWrap(w: integer; var s: array of char);
begin
  assert(Strings.Length(s) < len(s), 20);
  case w of
    1, 3: Open(s, "seq")
  | 2: Open(s, "else")
  | 4: Open(s, "imports")
  | 5: Open(s, "decls")
  | 6: Open(s, "locals")
  | 7: Open(s, "body")
  | 8: Open(s, "header")
  else Open(s, "?")
  end
end OpenWrap;

(*@ purpose: Дописать дочерний список ячейки slot узла n вида k с обёрткой по Wrap.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    pre 22: Strings.Length(s) < len(s)
    variant: n
    modifies: s
*)
procedure Slot(t: Ast.Tree; n, k, slot: integer; var s: array of char);
  var w, c: integer;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  assert(Strings.Length(s) < len(s), 22);
  c := Ast.Child(t, n, slot);
  w := Wrap(k, slot);
  if (w = 0) or (w >= 3) & (c = Ast.NoNode) then List(t, n, c, s)
  else
    Put(s, " ");
    OpenWrap(w, s);
    List(t, n, c, s);
    Put(s, ")")
  end
end Slot;

procedure Show(t: Ast.Tree; n: integer; var s: array of char);
  var k, c, i: integer;
begin
  assert(t # nil, 20);
  assert(Strings.Length(s) < len(s), 21);
  if ~Ast.IsNode(t, n) then
    Put(s, "?")
  else
    k := Ast.Kind(t, n);
    if k = Ast.NIdent then
      c := Ast.Child(t, n, 0);
      if c # Ast.NoNode then Show(t, c, s); Put(s, ".") end;
      PutStr(t, Ast.Str(t, n), s)
    elsif k = Ast.NIntLit then PutInt(s, Ast.Val(t, n))
    elsif k = Ast.NRealLit then PutStr(t, Ast.Str(t, n), s)
    elsif k = Ast.NCharLit then Put(s, "#"); PutInt(s, Ast.Val(t, n))
    elsif k = Ast.NStringLit then Put(s, '"'); PutStr(t, Ast.Str(t, n), s); Put(s, '"')
    elsif k = Ast.NNil then Put(s, "nil")
    else
      Head(t, n, k, s);
      for i := 0 to Ast.Children - 1 do Slot(t, n, k, i, s) end;
      if (k = Ast.NSelect) or (k = Ast.NTransition) then Put(s, " "); PutStr(t, Ast.Str(t, n), s)
      end;
      Put(s, ")")
    end
  end
end Show;

(*@ purpose: Записать в s представление узла n.
    pre 20: t # nil
    pre 21: len(s) >= 2
    post 60: Strings.Length(s) < len(s)
    modifies: s
    example: для узла NNil Render даёт s = "nil"
*)
procedure Render*(t: Ast.Tree; n: integer; var s: array of char);
begin
  assert(t # nil, 20);
  assert(len(s) >= 2, 21);
  s[0] := 0X;
  Show(t, n, s);
  assert(Strings.Length(s) < len(s), 60)
end Render;

end AstShow.
