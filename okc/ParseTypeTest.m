(*@ module: ParseTypeTest
    kind: test
    purpose: Тесты контракта ParseType.
*)
module ParseTypeTest;

import Ast, AstShow, Diag, Out, ParseType, PState, Scan, Strings;

var
  bad: integer;
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  s: array 4096 of char;
  text: array 4096 of char;
  root, a, b, first, last, i: integer;

(*@ purpose: Начать разбор src с новыми деревом и диагностиками.
    modifies: state
*)
procedure Start(src: array of char);
begin
  t := Ast.New();
  d := Diag.New();
  p := PState.New(src, t, d)
end Start;

(*@ purpose: Проверить, что тип src разобран до конца текста и даёт представление expected.
    modifies: state
*)
procedure Check(src, expected: array of char);
begin
  Start(src);
  root := ParseType.Type(p);
  assert(~PState.Failed(p));
  assert(PState.Kind(p) = Scan.Eof);
  assert(Diag.Errors(d) = 0);
  AstShow.Render(t, root, s);
  assert(s = expected)
end Check;

(*@ purpose: Проверить, что разбор типа src остановлен ровно одной ошибкой.
    modifies: state
*)
procedure Fails(src: array of char);
begin
  Start(src);
  root := ParseType.Type(p);
  assert(PState.Failed(p));
  assert(Diag.Errors(d) = 1)
end Fails;

(*@ purpose: Проверить Fails и позицию ошибки (line, col).
    modifies: state
*)
procedure FailsAt(src: array of char; line, col: integer);
begin
  Fails(src);
  assert((Diag.Line(d, 0) = line) & (Diag.Col(d, 0) = col))
end FailsAt;

(*@ purpose: Проверить, что формальные параметры src дают представления params и result.
    modifies: state
*)
procedure CheckPars(src, params, result: array of char);
  var pa, re: integer; buf: array 512 of char;
begin
  Start(src);
  ParseType.FormalPars(p, pa, re);
  assert(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  buf[0] := 0X;
  (*@ invariant -: buf -- представления параметров до pa
      variant: Ast.Count(t) - pa
  *)
  while pa # Ast.NoNode do
    AstShow.Render(t, pa, s);
    if buf[0] # 0X then Strings.Append(" ", buf) end;
    Strings.Append(s, buf);
    pa := Ast.Next(t, pa)
  end;
  assert(buf = params);
  AstShow.Render(t, re, s);
  if re = Ast.NoNode then s[0] := 0X end;
  assert(s = result)
end CheckPars;

(*@ purpose: Проверить, что разбор src остановлен ошибкой с текстом msg; несовпадение
      печатается и считается в bad.
    modifies: state
*)
procedure FailsWith(src, msg: array of char);
  var m: array Diag.MaxText of char;
begin
  Start(src);
  root := ParseType.Type(p);
  m[0] := 0X;
  if Diag.Errors(d) >= 1 then Diag.GetText(d, 0, m) end;
  if ~PState.Failed(p) or (Diag.Errors(d) # 1) or (m # msg) then
    Out.String("FailsWith: "); Out.String(src); Out.String(" -> "); Out.String(m); Out.Ln;
    inc(bad)
  end
end FailsWith;

begin
  (* имена *)
  Check("integer", "integer");
  Check("M.T", "M.T");

  (* массивы *)
  Check("array 10 of integer", "(array 10 integer)");
  Check("array of char", "(array char)");
  Check("array 3, 4 of real", "(array 3 4 real)");
  Check("array N + 1 of array 2 of T", "(array (+ N 1) (array 2 T))");
  Check("array of array of char", "(array (array char))");

  (* указатели *)
  Check("pointer to T", "(pointer T)");
  Check("pointer to record a: T end", "(pointer (record (field a T)))");
  Check("pointer to pointer to M.T", "(pointer (pointer M.T))");
  Check("linear pointer to T", "(linear T)");
  Check("linear pointer to array of char", "(linear (array char))");
  FailsWith("linear to T", "pointer expected");

  (* записи *)
  Check("record end", "(record)");
  Check("record x*, y: integer; z: T end",
    "(record (field x* integer) (field y integer) (field z T))");
  Check("record a: T; end", "(record (field a T))");
  Check("record ; a: T; ; b: U end", "(record (field a T) (field b U))");
  Check("record p: pointer to record q: T end end",
    "(record (field p (pointer (record (field q T)))))");
  Check("record f: procedure (x: T) end", "(record (field f (proc (param x T))))");

  (* процедурные типы *)
  Check("procedure", "(proc)");
  Check("procedure ()", "(proc)");
  Check("procedure (x: integer)", "(proc (param x integer))");
  Check("procedure (a, b: T; var c: array of char): boolean",
    "(proc (param a T) (param b T) (var c (array char)) boolean)");
  Check("procedure (): M.T", "(proc M.T)");

  (* общий узел типа у группы имён *)
  Start("record x, y: integer end");
  root := ParseType.Type(p);
  a := Ast.Child(t, root, 0);
  b := Ast.Next(t, a);
  assert((Ast.Kind(t, a) = Ast.NField) & (Ast.Kind(t, b) = Ast.NField));
  assert(Ast.Child(t, a, 0) = Ast.Child(t, b, 0));
  assert(Ast.Child(t, a, 0) < a);
  assert((Ast.Line(t, a) = 1) & (Ast.Col(t, a) = 8) & (Ast.Col(t, b) = 11));
  assert(Ast.Val(t, a) = 0);
  Ast.GetString(t, Ast.Str(t, a), s); assert(s = "x");

  (* позиции: узел типа -- в ключевом слове *)
  Start("  pointer to T");
  root := ParseType.Type(p);
  assert((Ast.Kind(t, root) = Ast.NPointerType) & (Ast.Col(t, root) = 3));

  (* глубокая вложенность *)
  text[0] := 0X;
  for i := 1 to 200 do Strings.Append("pointer to ", text) end;
  Strings.Append("T", text);
  Start(text);
  root := ParseType.Type(p);
  assert(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  assert(Ast.Count(t) = 202);

  (* Group *)
  Start("a*, b: T; c: U");
  first := Ast.NoNode; last := Ast.NoNode;
  ParseType.Group(p, Ast.NVarDecl, 0, first, last);
  assert(~PState.Failed(p) & (PState.Kind(p) = Scan.Semicolon));
  assert((Ast.Kind(t, first) = Ast.NVarDecl) & (Ast.Val(t, first) = 1));
  assert(Ast.Next(t, first) = last);
  assert(Ast.Val(t, last) = 0);
  assert(PState.Accept(p, Scan.Semicolon));
  ParseType.Group(p, Ast.NVarDecl, 0, first, last);
  assert(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  assert(Ast.Next(t, Ast.Next(t, first)) = last);
  Ast.GetString(t, Ast.Str(t, last), s); assert(s = "c");
  Start("v: T");
  first := Ast.NoNode; last := Ast.NoNode;
  ParseType.Group(p, Ast.NParam, 1, first, last);
  assert((first = last) & (Ast.Val(t, first) = 1) & (Ast.Kind(t, first) = Ast.NParam));

  (* FormalPars *)
  CheckPars("", "", "");
  CheckPars("()", "", "");
  CheckPars("(x: T)", "(param x T)", "");
  CheckPars("(x: T; var y: U): R", "(param x T) (var y U)", "R");
  Start("x");
  ParseType.FormalPars(p, a, b);
  assert((a = Ast.NoNode) & (b = Ast.NoNode) & (PState.Kind(p) = Scan.Ident));
  assert(~PState.Failed(p));

  (* предел числа имён в группе *)
  text[0] := 0X;
  for i := 1 to ParseType.MaxNames - 1 do Strings.Append("a, ", text) end;
  Strings.Append("a: T", text);
  Start(text);
  first := Ast.NoNode; last := Ast.NoNode;
  ParseType.Group(p, Ast.NVarDecl, 0, first, last);
  assert(~PState.Failed(p));
  text[0] := 0X;
  for i := 1 to ParseType.MaxNames do Strings.Append("a, ", text) end;
  Strings.Append("a: T", text);
  Start(text);
  first := Ast.NoNode; last := Ast.NoNode;
  ParseType.Group(p, Ast.NVarDecl, 0, first, last);
  assert(PState.Failed(p) & (Diag.Errors(d) = 1));

  (* ошибки *)
  Fails("");
  Fails("1");
  Fails("array of");
  Fails("array 3 integer");
  Fails("array 3, of T");
  Fails("array");
  Fails("pointer T");
  Fails("pointer to");
  Fails("record a: T");
  Fails("record x T end");
  Fails("record : T end");
  Fails("record a, : T end");
  Fails("record a: end");
  Fails("record (B) end");
  Fails("record x-: T end");
  Fails("procedure (x)");
  Fails("procedure (x: )");
  Fails("procedure (x: T");
  Fails("procedure (x: T;)");
  Fails("procedure (): ");
  Fails("procedure (): 1");
  Fails("procedure (x*: T)");
  Fails("procedure (var var x: T)");
  Fails("$");
  Fails("array 3 of $");
  FailsAt("", 1, 1);
  FailsAt("pointer T", 1, 9);
  FailsAt("record (B) end", 1, 8);
  FailsAt("record x-: T end", 1, 9);
  FailsAt("procedure (x*: T)", 1, 13);

  (* после остановки всё тихо *)
  Start("pointer T");
  root := ParseType.Type(p);
  assert(PState.Failed(p) & (Diag.Errors(d) = 1));
  root := ParseType.Type(p);
  first := Ast.NoNode; last := Ast.NoNode;
  ParseType.Group(p, Ast.NField, 0, first, last);
  ParseType.FormalPars(p, a, b);
  assert(Diag.Errors(d) = 1);
  assert((first = Ast.NoNode) & (last = Ast.NoNode));


  (* текст каждой ошибки разбора *)
  bad := 0;
  FailsWith("record x integer end", "colon expected");
  FailsWith("record x: integer", "end expected");
  FailsWith("procedure (var: integer)", "identifier expected");
  FailsWith("M.", "identifier expected");
  FailsWith("array 10 integer", "of expected");
  FailsWith("procedure (a*: integer)", "parameters cannot be exported");
  FailsWith("record x-: integer end", "read-only export mark is not supported");
  FailsWith("record (T) x: integer end", "record extension is not supported");
  FailsWith("procedure (a: integer", "right parenthesis expected");
  FailsWith("pointer R", "to expected");
  FailsWith("+", "type expected");
  (* контракты и концы каналов (PROCESSES.md, раздел 4) *)
  Check("contract client A, B; server C; rest S: A -> T, B -> S; T: C -> S end",
    "(contract (client A) (client B) (server C) (rest S (-> A T) (-> B S)) (state T (-> C S)))");
  Check("contract server M.R; client Q; X: Q -> X; end",
    "(contract (server M.R) (client Q) (state X (-> Q X)))");
  Check("client of P", "(client-of P)");
  Check("server of M.P", "(server-of M.P)");
  FailsWith("contract client A; S: A - T end", "-> expected");
  FailsWith("contract client A; S A -> T end", "colon expected");
  FailsWith("server P", "of expected");
  text := "record a";
  for i := 1 to ParseType.MaxNames do Strings.Append(", a", text) end;
  Strings.Append(": integer end", text);
  FailsWith(text, "too many names in one declaration");
  assert(bad = 0);
  Out.String("ParseTypeTest: OK"); Out.Ln
end ParseTypeTest.
