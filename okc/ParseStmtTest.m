(*@ module: ParseStmtTest
    kind: test
    purpose: Тесты контракта ParseStmt.
*)
module ParseStmtTest;

import Ast, AstShow, Diag, Out, ParseStmt, PState, Scan, Strings;

var
  bad: integer;
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  s: array 4096 of char;
  text: array 8192 of char;
  root, first, last, i: integer;

(*@ purpose: Начать разбор src с новыми деревом и диагностиками; знак ` -- перевод строки.
    modifies: state
*)
procedure Start(src: array of char);
  var j: integer;
begin
  for j := 0 to len(src) - 1 do
    if src[j] = "`" then src[j] := 0AX end
  end;
  t := Ast.New();
  d := Diag.New();
  p := PState.New(src, t, d)
end Start;

(*@ purpose: Записать в out представления узлов списка с n через " | ".
    modifies: out
*)
procedure Items(n: integer; var out: array of char);
  var item: array 1024 of char;
begin
  out[0] := 0X;
  (*@ invariant -: out -- представления узлов списка до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    AstShow.Render(t, n, item);
    if out[0] # 0X then Strings.Append(" | ", out) end;
    Strings.Append(item, out);
    n := Ast.Next(t, n)
  end
end Items;

(*@ purpose: Проверить, что последовательность src разобрана до конца текста и даёт список
      узлов с представлением expected.
    modifies: state
*)
procedure Check(src, expected: array of char);
begin
  Start(src);
  root := ParseStmt.Seq(p);
  assert(~PState.Failed(p));
  assert(PState.Kind(p) = Scan.Eof);
  assert(Diag.Errors(d) = 0);
  Items(root, s);
  assert(s = expected)
end Check;

(*@ purpose: Проверить, что разбор src дошёл до лексемы вида kind без ошибок.
    modifies: state
*)
procedure Stops(src: array of char; kind: integer; expected: array of char);
begin
  Start(src);
  root := ParseStmt.Seq(p);
  assert(~PState.Failed(p));
  assert(PState.Kind(p) = kind);
  Items(root, s);
  assert(s = expected)
end Stops;

(*@ purpose: Проверить, что разбор src остановлен ровно одной ошибкой в позиции (line, col).
    modifies: state
*)
procedure FailsAt(src: array of char; line, col: integer);
begin
  Start(src);
  root := ParseStmt.Seq(p);
  assert(PState.Failed(p));
  assert(Diag.Errors(d) = 1);
  assert((Diag.Line(d, 0) = line) & (Diag.Col(d, 0) = col))
end FailsAt;

(*@ purpose: Проверить, что разбор src остановлен ровно одной ошибкой.
    modifies: state
*)
procedure Fails(src: array of char);
begin
  Start(src);
  root := ParseStmt.Seq(p);
  assert(PState.Failed(p));
  assert(Diag.Errors(d) = 1)
end Fails;

(*@ purpose: Проверить, что разбор src остановлен ошибкой с текстом msg; несовпадение
      печатается и считается в bad.
    modifies: state
*)
procedure FailsWith(src, msg: array of char);
  var m: array Diag.MaxText of char;
begin
  Start(src);
  root := ParseStmt.Seq(p);
  m[0] := 0X;
  if Diag.Errors(d) >= 1 then Diag.GetText(d, 0, m) end;
  if ~PState.Failed(p) or (Diag.Errors(d) # 1) or (m # msg) then
    Out.String("FailsWith: "); Out.String(src); Out.String(" -> "); Out.String(m); Out.Ln;
    inc(bad)
  end
end FailsWith;

begin
  (* пусто *)
  Start("");
  assert(ParseStmt.Seq(p) = Ast.NoNode);
  assert(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  Check(";", "");
  Check(";;;", "");

  (* присваивание и вызов *)
  Check("x := 1", "(:= x 1)");
  Check("a.b[i]^ := f(x) + 2", "(:= (^ ([] (. a b) i)) (+ (call f x) 2))");
  Check("p", "(do p)");
  Check("p()", "(do() p)");
  Check("p(1, x)", "(do() p 1 x)");
  Check("M.p(x)", "(do() (. M p) x)");
  Check("x := 1; y := 2", "(:= x 1) | (:= y 2)");
  Check("x := 1;; y := 2;", "(:= x 1) | (:= y 2)");

  (* if *)
  Check("if a then x := 1 end", "(if a (seq (:= x 1)))");
  Check("if a then x := 1 else y := 2 end", "(if a (seq (:= x 1)) (seq (:= y 2)))");
  Check("if a then x := 1 elsif b then y := 2 else z := 3 end",
    "(if a (seq (:= x 1)) (seq (if b (seq (:= y 2)) (seq (:= z 3)))))");
  Check("if a then end", "(if a (seq))");
  Check("if a then elsif b then end", "(if a (seq) (seq (if b (seq))))");
  Check("if a then x := 1; y := 2 end", "(if a (seq (:= x 1) (:= y 2)))");

  (* case *)
  Check("case x of 1: a := 1 | 2, 3..5: b := 2 else c := 3 end",
    "(case x (arm (.. 1) (seq (:= a 1))) (arm (.. 2) (.. 3 5) (seq (:= b 2))) (else (:= c 3)))");
  Check("case x of else end", "(case x (else))");
  Check("case x of | 1: a := 1 | else end", "(case x (arm (.. 1) (seq (:= a 1))) (else))");
  Check("case k of Scan.Plus: a := 1 else end",
    "(case k (arm (.. (. Scan Plus)) (seq (:= a 1))) (else))");
  Check("case x of 1: else end", "(case x (arm (.. 1) (seq)) (else))");

  (* циклы *)
  Check("while i < n do i := i + 1 end", "(while (< i n) (seq (:= i (+ i 1))))");
  Check("repeat x := 1 until a", "(repeat (seq (:= x 1)) a)");
  Check("repeat until a", "(repeat (seq) a)");
  Check("for i := 0 to 9 do s := s + i end", "(for i 0 9 (seq (:= s (+ s i))))");
  Check("for i := 9 to 0 by -1 do end", "(for i 9 0 (- 1) (seq))");

  (* return *)
  Check("return", "(return)");
  Check("return x + 1", "(return (+ x 1))");
  Check("if a then return end", "(if a (seq (return)))");
  Check("return; x := 1", "(return) | (:= x 1)");

  (* вложенность *)
  Check("while a do if b then x := 1 end; y := 2 end",
    "(while a (seq (if b (seq (:= x 1))) (:= y 2)))");

  (* аннотации *)
  Check("(*@ a: b *) x := 1", '(@ " a: b ") | (:= x 1)');
  Check("x := 1 (*@ c: d *)", '(:= x 1) | (@ " c: d ")');
  Check("(*@ a: b *)", '(@ " a: b ")');
  Check("(*@ e: f *) while a do (*@ g: h *) x := 1 end",
    '(@ " e: f ") | (while a (seq (@ " g: h ") (:= x 1)))');
  Check("if a then x := 1 (*@ e: f *) end", '(if a (seq (:= x 1) (@ " e: f ")))');
  Check("x := 1; (*@ a: b *) (*@ c: d *) y := 2",
    '(:= x 1) | (@ " a: b ") | (@ " c: d ") | (:= y 2)');
  assert(PState.PendingCount(p) = 0);

  (* остановка на завершающем слове; остаток текста не потребляется *)
  Stops("x := 1 end", Scan.KwEnd, "(:= x 1)");
  Stops("x := 1 else", Scan.KwElse, "(:= x 1)");
  Stops("x := 1 until", Scan.KwUntil, "(:= x 1)");
  Stops("x := 1 | y", Scan.Bar, "(:= x 1)");
  Stops("x := 1 y := 2", Scan.Ident, "(:= x 1)");
  Stops("return 1 2", Scan.Int, "(return 1)");
  Stops("end", Scan.KwEnd, "");

  (* позиции *)
  Start("  x := 1");
  root := ParseStmt.Seq(p);
  assert((Ast.Kind(t, root) = Ast.NAssign) & (Ast.Line(t, root) = 1) & (Ast.Col(t, root) = 5));
  Start("`  p(1)");
  root := ParseStmt.Seq(p);
  assert((Ast.Kind(t, root) = Ast.NCallStmt) & (Ast.Line(t, root) = 2) & (Ast.Col(t, root) = 3));
  assert(Ast.Val(t, root) = 1);
  Start("if a then elsif b then end");
  root := ParseStmt.Seq(p);
  assert((Ast.Kind(t, root) = Ast.NIf) & (Ast.Col(t, root) = 1));
  assert(Ast.Col(t, Ast.Child(t, root, 2)) = 11);
  Start("case x of 1: else end");
  root := ParseStmt.Seq(p);
  assert(Ast.Col(t, Ast.Child(t, root, 1)) = 11);
  Start("for i := 0 to 1 do end");
  root := ParseStmt.Seq(p);
  Ast.GetString(t, Ast.Str(t, root), s); assert(s = "i");
  assert((Ast.Col(t, root) = 1) & (Ast.Child(t, root, 2) = Ast.NoNode));

  (* глубокая вложенность *)
  text[0] := 0X;
  for i := 1 to 100 do Strings.Append("if a then ", text) end;
  Strings.Append("x := 1", text);
  for i := 1 to 100 do Strings.Append(" end", text) end;
  Start(text);
  root := ParseStmt.Seq(p);
  assert(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  assert(Ast.Count(t) = 204);

  (* AppendAnnots *)
  Start("(*@ a: b *) (*@ c: d *) x");
  first := Ast.NoNode; last := Ast.NoNode;
  ParseStmt.AppendAnnots(p, first, last);
  assert((first # Ast.NoNode) & (Ast.Next(t, first) = last) & (first # last));
  assert(PState.PendingCount(p) = 0);
  ParseStmt.AppendAnnots(p, first, last);
  assert(Ast.Next(t, last) = Ast.NoNode);
  Start("x");
  first := Ast.NoNode; last := Ast.NoNode;
  ParseStmt.AppendAnnots(p, first, last);
  assert((first = Ast.NoNode) & (last = Ast.NoNode));

  (* запрещённые конструкции *)
  FailsAt("loop end", 1, 1);
  FailsAt("x := 1; exit", 1, 9);
  FailsAt("with x: T do end", 1, 1);

  (* ошибки *)
  Fails("x :=");
  Fails(":= 1");
  Fails("1 := 2");
  Fails("x := )");
  Fails("p(");
  Fails("p(1");
  Fails("if a x end");
  Fails("if a then x := 1");
  Fails("if then end");
  Fails("if a then elsif end");
  Fails("if a then else");
  Fails("case x of 1 a end");
  Fails("case x of 1: a := 1 end");
  Fails("case of else end");
  Fails("case x else end");
  Fails("case x of 1: else");
  Fails("case x of 1,: else end");
  Fails("while a end");
  Fails("while a do");
  Fails("while do end");
  Fails("repeat x := 1");
  Fails("repeat until");
  Fails("for := 1 to 2 do end");
  Fails("for i = 1 to 2 do end");
  Fails("for i := 1 do end");
  Fails("for i := 1 to 2 by do end");
  Fails("for i := 1 to 2 do");
  Fails("for a.b := 1 to 2 do end");
  Fails("return )");
  Fails("$");
  Fails("x := 1 $");
  FailsAt("x := ;", 1, 6);
  FailsAt("1 := 2", 1, 1);
  FailsAt("if a then", 1, 10);
  FailsAt("case x of 1: a := 1 end", 1, 21);

  (* после остановки всё тихо *)
  Start("x := ;");
  root := ParseStmt.Seq(p);
  assert(PState.Failed(p) & (Diag.Errors(d) = 1));
  root := ParseStmt.Seq(p);
  assert(root = Ast.NoNode);
  first := Ast.NoNode; last := Ast.NoNode;
  ParseStmt.AppendAnnots(p, first, last);
  assert((first = Ast.NoNode) & (Diag.Errors(d) = 1));


  (* текст каждой ошибки разбора *)
  bad := 0;
  FailsWith("case x of 1 y := 1 else end", "colon expected");
  FailsWith("while x y := 1 end", "do expected");
  FailsWith("case x of 1: y := 1 end", "else expected");
  FailsWith("if x then y := 1", "end expected");
  FailsWith("for 1 := 1 to 2 do end", "identifier expected");
  FailsWith("loop end", "loop, exit and with are not supported");
  FailsWith("case x 1: y := 1 else end", "of expected");
  FailsWith("f(1", "right parenthesis expected");
  Check("spawn Worker(s, 2)", "(spawn Worker s 2)");
  Check("spawn M.Run()", "(spawn (. M Run))");
  Check("select | receive(e, m): P(m) | closed(a): x := 1 else y := 2 end",
    "(select (alt receive e m (seq (do() P m))) (alt closed a (seq (:= x 1))) (else (:= y 2)))");
  Check("select receive(e, m): else end", "(select (alt receive e m (seq)) (else))");
  FailsWith("spawn Worker", "left parenthesis expected");
  FailsWith("select receive(e, m) x := 1 else end", "colon expected");
  FailsWith("select receive(e, m): end", "else expected");
  FailsWith("if x y := 1 end", "then expected");
  FailsWith("for i := 1 2 do end", "to expected");
  FailsWith("repeat y := 1", "until expected");
  FailsWith("x := 1; )", "statement expected");
  FailsWith("for i 1 to 2 do end", "assignment expected");
  assert(bad = 0);
  Out.String("ParseStmtTest: OK"); Out.Ln
end ParseStmtTest.
