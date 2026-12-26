(*@ module: ParseStmt
    kind: lib
    purpose: Разбор операторов и последовательностей операторов Оберона-К в узлы дерева.
    note: Разбор останавливается на первой ошибке (PState.Failed). Аннотации, встретившиеся
      в тексте, становятся узлами NAnnot в списке операторов в том месте, где их забирает
      Seq: перед оператором и в конце последовательности. Пустой оператор узла не создаёт.
      loop, exit и with не входят в подмножество и отвергаются. Ветвь elsif -- вложенный
      NIf в ветви else. case требует ветви else (она может быть пустой). Процедуры цикла
      рекурсии Seq, Stmt, IfStmt, CaseStmt, Arm, WhileStmt, RepeatStmt и ForStmt объединены
      вариантом PState.Remaining(p): перед каждым повторным входом в одну и ту же процедуру
      потребляется хотя бы одна лексема.
*)
module ParseStmt;

import Ast, ParseExpr, PState, Scan;

(*@ purpose: Дописать в конец списка (first, last) узлы NAnnot для отложенных аннотаций.
    pre 20: p # nil
    pre 21: (first = Ast.NoNode) = (last = Ast.NoNode)
    pre 22: (last = Ast.NoNode) or Ast.IsNode(PState.Tree(p), last)
    post 60: (first = Ast.NoNode) = (last = Ast.NoNode)
    post 61: PState.PendingCount(p) = 0
    modifies: p^, first, last, PState.Tree(p)^
    example: для текста из одной аннотации и слова x: к списку добавляется один NAnnot
*)
procedure AppendAnnots*(p: PState.Parser; var first, last: integer);
  var af, al: integer;
begin
  assert(p # nil, 20);
  assert((first = Ast.NoNode) = (last = Ast.NoNode), 21);
  assert((last = Ast.NoNode) or Ast.IsNode(PState.Tree(p), last), 22);
  PState.TakeAnnots(p, af, al);
  if af # Ast.NoNode then
    if first = Ast.NoNode then first := af else Ast.SetNext(PState.Tree(p), last, af) end;
    last := al
  end;
  assert((first = Ast.NoNode) = (last = Ast.NoNode), 60);
  assert(PState.PendingCount(p) = 0, 61)
end AppendAnnots;

(*@ purpose: Разобрать метку варианта case: значение или диапазон lo..hi; результат -- NRange.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NRange)
    modifies: p^, PState.Tree(p)^
    example: для текста "2..5": NRange с границами 2 и 5
*)
procedure Label(p: PState.Parser): integer;
  var result, oldPos, line, col, lo, hi: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  lo := ParseExpr.Expr(p);
  hi := Ast.NoNode;
  if PState.Accept(p, Scan.Upto) then hi := ParseExpr.Expr(p) end;
  result := PState.Mk(p, Ast.NRange, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, lo);
    Ast.SetChild(PState.Tree(p), result, 1, hi)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NRange), 61);
  return result
end Label;

(*@ purpose: Разобрать оператор, начинающийся с обозначения: присваивание или вызов процедуры.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.Ident)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NAssign)
      or (Ast.Kind(PState.Tree(p), result) = Ast.NCallStmt)
    modifies: p^, PState.Tree(p)^
    example: для текста "x := 1": NAssign
*)
procedure Simple(p: PState.Parser): integer;
  var result, oldPos, line, col, d, rhs, args, parens: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.Ident), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  d := ParseExpr.Designator(p);
  args := Ast.NoNode; parens := 0;
  if PState.Kind(p) = Scan.Becomes then
    line := PState.Line(p); col := PState.Col(p);
    PState.Next(p);
    rhs := ParseExpr.Expr(p);
    result := PState.Mk(p, Ast.NAssign, line, col);
    if result # Ast.NoNode then
      Ast.SetChild(PState.Tree(p), result, 0, d);
      Ast.SetChild(PState.Tree(p), result, 1, rhs)
    end
  else
    if PState.Accept(p, Scan.LParen) then
      parens := 1;
      if PState.Kind(p) # Scan.RParen then args := ParseExpr.ExprList(p) end;
      PState.Expect(p, Scan.RParen, "right parenthesis expected")
    end;
    result := PState.Mk(p, Ast.NCallStmt, line, col);
    if result # Ast.NoNode then
      Ast.SetVal(PState.Tree(p), result, parens);
      Ast.SetChild(PState.Tree(p), result, 0, d);
      Ast.SetChild(PState.Tree(p), result, 1, args)
    end
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NAssign)
      or (Ast.Kind(PState.Tree(p), result) = Ast.NCallStmt), 61);
  return result
end Simple;

(*@ purpose: Разобрать последовательность операторов через точку с запятой; результат --
      первый узел списка или NoNode, если операторов и аннотаций нет.
    pre 20: p # nil
    post 60: PState.Failed(p) or (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "x := 1; y := 2": два узла NAssign, связанные через next
*)
procedure ^ Seq*(p: PState.Parser): integer;

(*@ purpose: Разобрать вариант case: метки через запятую, двоеточие и операторы; результат -- NArm.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NArm)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "1, 3..5: x := 1": NArm с двумя метками
*)
procedure Arm(p: PState.Parser): integer;
  var result, oldPos, line, col, labels, last, body: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  labels := Ast.NoNode; last := Ast.NoNode;
  (*@ invariant -: labels и last -- начало и конец списка уже разобранных меток
      variant: PState.Remaining(p)
  *)
  repeat
    PState.Link(p, labels, last, Label(p))
  until ~PState.Accept(p, Scan.Comma);
  PState.Expect(p, Scan.Colon, "colon expected");
  body := Seq(p);
  result := PState.Mk(p, Ast.NArm, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, labels);
    Ast.SetChild(PState.Tree(p), result, 1, body)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NArm), 61);
  return result
end Arm;

(*@ purpose: Разобрать условный оператор или ветвь elsif как вложенный; end принимает
      самый внутренний.
    pre 20: p # nil
    pre 21: PState.Failed(p) or ((PState.Kind(p) = Scan.KwIf) or (PState.Kind(p) = Scan.KwElsif))
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NIf)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "if a then x := 1 end": NIf без ветви else
*)
procedure IfStmt(p: PState.Parser): integer;
  var result, oldPos, line, col, cond, thenPart, elsePart: integer; isElsif: boolean;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or ((PState.Kind(p) = Scan.KwIf) or (PState.Kind(p) = Scan.KwElsif)), 21);
  oldPos := PState.Position(p);
  isElsif := PState.Kind(p) = Scan.KwElsif;
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  cond := ParseExpr.Expr(p);
  PState.Expect(p, Scan.KwThen, "then expected");
  thenPart := Seq(p);
  elsePart := Ast.NoNode;
  if PState.Kind(p) = Scan.KwElsif then
    elsePart := IfStmt(p)
  else
    if PState.Accept(p, Scan.KwElse) then elsePart := Seq(p) end;
    PState.Expect(p, Scan.KwEnd, "end expected")
  end;
  result := PState.Mk(p, Ast.NIf, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, cond);
    Ast.SetChild(PState.Tree(p), result, 1, thenPart);
    Ast.SetChild(PState.Tree(p), result, 2, elsePart);
    if isElsif then Ast.SetVal(PState.Tree(p), result, 1) end
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NIf), 61);
  return result
end IfStmt;

(*@ purpose: Разобрать оператор case с обязательной ветвью else.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwCase)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NCase)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "case x of 1: a := 1 else end": NCase с одним вариантом
*)
procedure CaseStmt(p: PState.Parser): integer;
  var result, oldPos, line, col, e, arms, last, k, elsePart: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwCase), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  e := ParseExpr.Expr(p);
  PState.Expect(p, Scan.KwOf, "of expected");
  arms := Ast.NoNode; last := Ast.NoNode;
  (*@ invariant -: arms и last -- начало и конец списка уже разобранных вариантов
      variant: PState.Remaining(p)
  *)
  repeat
    k := PState.Kind(p);
    if (k # Scan.Bar) & (k # Scan.KwElse) & (k # Scan.KwEnd) then
      PState.Link(p, arms, last, Arm(p))
    end
  until ~PState.Accept(p, Scan.Bar);
  PState.Expect(p, Scan.KwElse, "else expected");
  elsePart := Seq(p);
  PState.Expect(p, Scan.KwEnd, "end expected");
  result := PState.Mk(p, Ast.NCase, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, e);
    Ast.SetChild(PState.Tree(p), result, 1, arms);
    Ast.SetChild(PState.Tree(p), result, 2, elsePart)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NCase), 61);
  return result
end CaseStmt;

(*@ purpose: Разобрать оператор while.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwWhile)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NWhile)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "while a do x := 1 end": NWhile
*)
procedure WhileStmt(p: PState.Parser): integer;
  var result, oldPos, line, col, cond, body: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwWhile), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  cond := ParseExpr.Expr(p);
  PState.Expect(p, Scan.KwDo, "do expected");
  body := Seq(p);
  PState.Expect(p, Scan.KwEnd, "end expected");
  result := PState.Mk(p, Ast.NWhile, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, cond);
    Ast.SetChild(PState.Tree(p), result, 1, body)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NWhile), 61);
  return result
end WhileStmt;

(*@ purpose: Разобрать оператор repeat.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwRepeat)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NRepeat)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "repeat x := 1 until a": NRepeat
*)
procedure RepeatStmt(p: PState.Parser): integer;
  var result, oldPos, line, col, cond, body: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwRepeat), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  body := Seq(p);
  PState.Expect(p, Scan.KwUntil, "until expected");
  cond := ParseExpr.Expr(p);
  result := PState.Mk(p, Ast.NRepeat, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, body);
    Ast.SetChild(PState.Tree(p), result, 1, cond)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NRepeat), 61);
  return result
end RepeatStmt;

(*@ purpose: Разобрать оператор for с необязательным шагом by.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwFor)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NFor)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "for i := 0 to 9 do end": NFor с переменной i
*)
procedure ForStmt(p: PState.Parser): integer;
  var result, oldPos, line, col, str, start, stop, step, body: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwFor), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  str := Ast.NoStr;
  if PState.Kind(p) # Scan.Ident then PState.Fail(p, "identifier expected")
  else
    str := PState.LexemeStr(p);
    PState.Next(p)
  end;
  PState.Expect(p, Scan.Becomes, "assignment expected");
  start := ParseExpr.Expr(p);
  PState.Expect(p, Scan.KwTo, "to expected");
  stop := ParseExpr.Expr(p);
  step := Ast.NoNode;
  if PState.Accept(p, Scan.KwBy) then step := ParseExpr.Expr(p) end;
  PState.Expect(p, Scan.KwDo, "do expected");
  body := Seq(p);
  PState.Expect(p, Scan.KwEnd, "end expected");
  result := PState.Mk(p, Ast.NFor, line, col);
  if result # Ast.NoNode then
    Ast.SetStr(PState.Tree(p), result, str);
    Ast.SetChild(PState.Tree(p), result, 0, start);
    Ast.SetChild(PState.Tree(p), result, 1, stop);
    Ast.SetChild(PState.Tree(p), result, 2, step);
    Ast.SetChild(PState.Tree(p), result, 3, body)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NFor), 61);
  return result
end ForStmt;

(*@ purpose: Разобрать оператор return с необязательным выражением.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwReturn)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NReturn)
    modifies: p^, PState.Tree(p)^
    example: для текста "return x": NReturn с выражением x
*)
procedure ReturnStmt(p: PState.Parser): integer;
  var result, oldPos, line, col, k, e: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwReturn), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  e := Ast.NoNode;
  k := PState.Kind(p);
  if (k # Scan.Semicolon) & (k # Scan.KwEnd) & (k # Scan.KwElse) & (k # Scan.KwElsif)
      & (k # Scan.KwUntil) & (k # Scan.Bar) & (k # Scan.Eof) then
    e := ParseExpr.Expr(p)
  end;
  result := PState.Mk(p, Ast.NReturn, line, col);
  if result # Ast.NoNode then Ast.SetChild(PState.Tree(p), result, 0, e) end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NReturn), 61);
  return result
end ReturnStmt;

(*@ purpose: Разобрать имя процедуры и необязательные фактические параметры в скобках;
      d -- обозначение, args -- список аргументов.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    modifies: p^, PState.Tree(p)^, d, args
    example: для текста "Worker(c, 2)": обозначение Worker и два аргумента
*)
procedure CallParts(p: PState.Parser; var d, args: integer);
  var oldPos: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  d := ParseExpr.Designator(p); args := Ast.NoNode;
  PState.Expect(p, Scan.LParen, "left parenthesis expected");
  if PState.Kind(p) # Scan.RParen then args := ParseExpr.ExprList(p) end;
  PState.Expect(p, Scan.RParen, "right parenthesis expected");
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60)
end CallParts;

(*@ purpose: Разобрать запуск задачи: spawn процедура(аргументы).
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwSpawn)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NSpawn)
    modifies: p^, PState.Tree(p)^
    example: для текста "spawn Worker(s)": NSpawn
*)
procedure SpawnStmt(p: PState.Parser): integer;
  var result, oldPos, line, col, d, args: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwSpawn), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  CallParts(p, d, args);
  result := PState.Mk(p, Ast.NSpawn, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, d); Ast.SetChild(PState.Tree(p), result, 1, args)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NSpawn), 61);
  return result
end SpawnStmt;

(*@ purpose: Разобрать альтернативу select: операция(аргументы) ":" операторы.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NAlt)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "receive(e, m): Serve(m)": NAlt
*)
procedure Alt(p: PState.Parser): integer;
  var result, oldPos, line, col, d, args, body: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  if PState.Kind(p) # Scan.Ident then PState.Fail(p, "receive or closed expected") end;
  CallParts(p, d, args);
  PState.Expect(p, Scan.Colon, "colon expected");
  body := Seq(p);
  result := PState.Mk(p, Ast.NAlt, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, d); Ast.SetChild(PState.Tree(p), result, 1, args);
    Ast.SetChild(PState.Tree(p), result, 2, body)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NAlt), 61);
  return result
end Alt;

(*@ purpose: Разобрать select: альтернативы через | и обязательная ветвь else.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwSelect)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NSelectStmt)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "select | closed(e): x := 1 else end": NSelectStmt с одной альтернативой
*)
procedure SelectStmt(p: PState.Parser): integer;
  var result, oldPos, line, col, alts, last, k, elsePart: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwSelect), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  alts := Ast.NoNode; last := Ast.NoNode;
  (*@ invariant -: alts и last -- начало и конец списка разобранных альтернатив
      variant: PState.Remaining(p)
  *)
  repeat
    k := PState.Kind(p);
    if (k # Scan.Bar) & (k # Scan.KwElse) & (k # Scan.KwEnd) then
      PState.Link(p, alts, last, Alt(p))
    end
  until PState.Failed(p) or ~PState.Accept(p, Scan.Bar);
  PState.Expect(p, Scan.KwElse, "else expected");
  elsePart := Seq(p);
  PState.Expect(p, Scan.KwEnd, "end expected");
  result := PState.Mk(p, Ast.NSelectStmt, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, alts);
    Ast.SetChild(PState.Tree(p), result, 1, elsePart)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NSelectStmt), 61);
  return result
end SelectStmt;

(*@ purpose: Разобрать один оператор; пустой оператор даёт NoNode без потребления лексем.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result)
    post 61: PState.Failed(p) or (result # Ast.NoNode) or (PState.Position(p) = oldPos)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "; x": результат NoNode
*)
procedure Stmt(p: PState.Parser): integer;
  var result, oldPos, k: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  k := PState.Kind(p); result := Ast.NoNode;
  if k = Scan.Ident then result := Simple(p)
  elsif k = Scan.KwIf then result := IfStmt(p)
  elsif k = Scan.KwCase then result := CaseStmt(p)
  elsif k = Scan.KwWhile then result := WhileStmt(p)
  elsif k = Scan.KwRepeat then result := RepeatStmt(p)
  elsif k = Scan.KwFor then result := ForStmt(p)
  elsif k = Scan.KwReturn then result := ReturnStmt(p)
  elsif k = Scan.KwSpawn then result := SpawnStmt(p)
  elsif k = Scan.KwSelect then result := SelectStmt(p)
  elsif (k = Scan.KwLoop) or (k = Scan.KwExit) or (k = Scan.KwWith) then
    PState.Fail(p, "loop, exit and with are not supported")
  elsif (k # Scan.Semicolon) & (k # Scan.KwEnd) & (k # Scan.KwElse) & (k # Scan.KwElsif)
      & (k # Scan.KwUntil) & (k # Scan.Bar) & (k # Scan.Eof) then
    PState.Fail(p, "statement expected")
  end;
  assert(PState.Failed(p) or (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result), 60);
  assert(PState.Failed(p) or (result # Ast.NoNode) or (PState.Position(p) = oldPos), 61);
  return result
end Stmt;

procedure Seq*(p: PState.Parser): integer;
  var result, first, last: integer;
begin
  assert(p # nil, 20);
  first := Ast.NoNode; last := Ast.NoNode;
  (*@ invariant -: first и last -- начало и конец списка уже разобранных операторов
      variant: PState.Remaining(p)
  *)
  repeat
    AppendAnnots(p, first, last);
    PState.Link(p, first, last, Stmt(p))
  until ~PState.Accept(p, Scan.Semicolon);
  AppendAnnots(p, first, last);
  result := first;
  assert(PState.Failed(p) or (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result), 60);
  return result
end Seq;

end ParseStmt.
