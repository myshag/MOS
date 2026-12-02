(*@ module: ParseStmtTest
    kind: test
    purpose: Тесты контракта ParseStmt.
*)
MODULE ParseStmtTest;

IMPORT Ast, AstShow, Diag, Out, ParseStmt, PState, Scan, Strings;

VAR
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  s: ARRAY 4096 OF CHAR;
  text: ARRAY 8192 OF CHAR;
  root, first, last, i: INTEGER;

(*@ purpose: Начать разбор src с новыми деревом и диагностиками; знак ` -- перевод строки.
    modifies: state
*)
PROCEDURE Start(src: ARRAY OF CHAR);
  VAR j: INTEGER;
BEGIN
  FOR j := 0 TO LEN(src) - 1 DO
    IF src[j] = "`" THEN src[j] := 0AX END
  END;
  t := Ast.New();
  d := Diag.New();
  p := PState.New(src, t, d)
END Start;

(*@ purpose: Записать в out представления узлов списка с n через " | ".
    modifies: out
*)
PROCEDURE Items(n: INTEGER; VAR out: ARRAY OF CHAR);
  VAR item: ARRAY 1024 OF CHAR;
BEGIN
  out[0] := 0X;
  (*@ invariant -: out -- представления узлов списка до n
      variant: Ast.Count(t) - n
  *)
  WHILE n # Ast.NoNode DO
    AstShow.Render(t, n, item);
    IF out[0] # 0X THEN Strings.Append(" | ", out) END;
    Strings.Append(item, out);
    n := Ast.Next(t, n)
  END
END Items;

(*@ purpose: Проверить, что последовательность src разобрана до конца текста и даёт список
      узлов с представлением expected.
    modifies: state
*)
PROCEDURE Check(src, expected: ARRAY OF CHAR);
BEGIN
  Start(src);
  root := ParseStmt.Seq(p);
  ASSERT(~PState.Failed(p));
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(Diag.Errors(d) = 0);
  Items(root, s);
  ASSERT(s = expected)
END Check;

(*@ purpose: Проверить, что разбор src дошёл до лексемы вида kind без ошибок.
    modifies: state
*)
PROCEDURE Stops(src: ARRAY OF CHAR; kind: INTEGER; expected: ARRAY OF CHAR);
BEGIN
  Start(src);
  root := ParseStmt.Seq(p);
  ASSERT(~PState.Failed(p));
  ASSERT(PState.Kind(p) = kind);
  Items(root, s);
  ASSERT(s = expected)
END Stops;

(*@ purpose: Проверить, что разбор src остановлен ровно одной ошибкой в позиции (line, col).
    modifies: state
*)
PROCEDURE FailsAt(src: ARRAY OF CHAR; line, col: INTEGER);
BEGIN
  Start(src);
  root := ParseStmt.Seq(p);
  ASSERT(PState.Failed(p));
  ASSERT(Diag.Errors(d) = 1);
  ASSERT((Diag.Line(d, 0) = line) & (Diag.Col(d, 0) = col))
END FailsAt;

(*@ purpose: Проверить, что разбор src остановлен ровно одной ошибкой.
    modifies: state
*)
PROCEDURE Fails(src: ARRAY OF CHAR);
BEGIN
  Start(src);
  root := ParseStmt.Seq(p);
  ASSERT(PState.Failed(p));
  ASSERT(Diag.Errors(d) = 1)
END Fails;

BEGIN
  (* пусто *)
  Start("");
  ASSERT(ParseStmt.Seq(p) = Ast.NoNode);
  ASSERT(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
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

  (* IF *)
  Check("IF a THEN x := 1 END", "(if a (seq (:= x 1)))");
  Check("IF a THEN x := 1 ELSE y := 2 END", "(if a (seq (:= x 1)) (seq (:= y 2)))");
  Check("IF a THEN x := 1 ELSIF b THEN y := 2 ELSE z := 3 END",
    "(if a (seq (:= x 1)) (seq (if b (seq (:= y 2)) (seq (:= z 3)))))");
  Check("IF a THEN END", "(if a (seq))");
  Check("IF a THEN ELSIF b THEN END", "(if a (seq) (seq (if b (seq))))");
  Check("IF a THEN x := 1; y := 2 END", "(if a (seq (:= x 1) (:= y 2)))");

  (* CASE *)
  Check("CASE x OF 1: a := 1 | 2, 3..5: b := 2 ELSE c := 3 END",
    "(case x (arm (.. 1) (seq (:= a 1))) (arm (.. 2) (.. 3 5) (seq (:= b 2))) (else (:= c 3)))");
  Check("CASE x OF ELSE END", "(case x (else))");
  Check("CASE x OF | 1: a := 1 | ELSE END", "(case x (arm (.. 1) (seq (:= a 1))) (else))");
  Check("CASE k OF Scan.Plus: a := 1 ELSE END",
    "(case k (arm (.. (. Scan Plus)) (seq (:= a 1))) (else))");
  Check("CASE x OF 1: ELSE END", "(case x (arm (.. 1) (seq)) (else))");

  (* циклы *)
  Check("WHILE i < n DO i := i + 1 END", "(while (< i n) (seq (:= i (+ i 1))))");
  Check("REPEAT x := 1 UNTIL a", "(repeat (seq (:= x 1)) a)");
  Check("REPEAT UNTIL a", "(repeat (seq) a)");
  Check("FOR i := 0 TO 9 DO s := s + i END", "(for i 0 9 (seq (:= s (+ s i))))");
  Check("FOR i := 9 TO 0 BY -1 DO END", "(for i 9 0 (- 1) (seq))");

  (* RETURN *)
  Check("RETURN", "(return)");
  Check("RETURN x + 1", "(return (+ x 1))");
  Check("IF a THEN RETURN END", "(if a (seq (return)))");
  Check("RETURN; x := 1", "(return) | (:= x 1)");

  (* вложенность *)
  Check("WHILE a DO IF b THEN x := 1 END; y := 2 END",
    "(while a (seq (if b (seq (:= x 1))) (:= y 2)))");

  (* аннотации *)
  Check("(*@ a: b *) x := 1", '(@ " a: b ") | (:= x 1)');
  Check("x := 1 (*@ c: d *)", '(:= x 1) | (@ " c: d ")');
  Check("(*@ a: b *)", '(@ " a: b ")');
  Check("(*@ e: f *) WHILE a DO (*@ g: h *) x := 1 END",
    '(@ " e: f ") | (while a (seq (@ " g: h ") (:= x 1)))');
  Check("IF a THEN x := 1 (*@ e: f *) END", '(if a (seq (:= x 1) (@ " e: f ")))');
  Check("x := 1; (*@ a: b *) (*@ c: d *) y := 2",
    '(:= x 1) | (@ " a: b ") | (@ " c: d ") | (:= y 2)');
  ASSERT(PState.PendingCount(p) = 0);

  (* остановка на завершающем слове; остаток текста не потребляется *)
  Stops("x := 1 END", Scan.KwEnd, "(:= x 1)");
  Stops("x := 1 ELSE", Scan.KwElse, "(:= x 1)");
  Stops("x := 1 UNTIL", Scan.KwUntil, "(:= x 1)");
  Stops("x := 1 | y", Scan.Bar, "(:= x 1)");
  Stops("x := 1 y := 2", Scan.Ident, "(:= x 1)");
  Stops("RETURN 1 2", Scan.Int, "(return 1)");
  Stops("END", Scan.KwEnd, "");

  (* позиции *)
  Start("  x := 1");
  root := ParseStmt.Seq(p);
  ASSERT((Ast.Kind(t, root) = Ast.NAssign) & (Ast.Line(t, root) = 1) & (Ast.Col(t, root) = 5));
  Start("`  p(1)");
  root := ParseStmt.Seq(p);
  ASSERT((Ast.Kind(t, root) = Ast.NCallStmt) & (Ast.Line(t, root) = 2) & (Ast.Col(t, root) = 3));
  ASSERT(Ast.Val(t, root) = 1);
  Start("IF a THEN ELSIF b THEN END");
  root := ParseStmt.Seq(p);
  ASSERT((Ast.Kind(t, root) = Ast.NIf) & (Ast.Col(t, root) = 1));
  ASSERT(Ast.Col(t, Ast.Child(t, root, 2)) = 11);
  Start("CASE x OF 1: ELSE END");
  root := ParseStmt.Seq(p);
  ASSERT(Ast.Col(t, Ast.Child(t, root, 1)) = 11);
  Start("FOR i := 0 TO 1 DO END");
  root := ParseStmt.Seq(p);
  Ast.GetString(t, Ast.Str(t, root), s); ASSERT(s = "i");
  ASSERT((Ast.Col(t, root) = 1) & (Ast.Child(t, root, 2) = Ast.NoNode));

  (* глубокая вложенность *)
  text[0] := 0X;
  FOR i := 1 TO 100 DO Strings.Append("IF a THEN ", text) END;
  Strings.Append("x := 1", text);
  FOR i := 1 TO 100 DO Strings.Append(" END", text) END;
  Start(text);
  root := ParseStmt.Seq(p);
  ASSERT(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  ASSERT(Ast.Count(t) = 204);

  (* AppendAnnots *)
  Start("(*@ a: b *) (*@ c: d *) x");
  first := Ast.NoNode; last := Ast.NoNode;
  ParseStmt.AppendAnnots(p, first, last);
  ASSERT((first # Ast.NoNode) & (Ast.Next(t, first) = last) & (first # last));
  ASSERT(PState.PendingCount(p) = 0);
  ParseStmt.AppendAnnots(p, first, last);
  ASSERT(Ast.Next(t, last) = Ast.NoNode);
  Start("x");
  first := Ast.NoNode; last := Ast.NoNode;
  ParseStmt.AppendAnnots(p, first, last);
  ASSERT((first = Ast.NoNode) & (last = Ast.NoNode));

  (* запрещённые конструкции *)
  FailsAt("LOOP END", 1, 1);
  FailsAt("x := 1; EXIT", 1, 9);
  FailsAt("WITH x: T DO END", 1, 1);

  (* ошибки *)
  Fails("x :=");
  Fails(":= 1");
  Fails("1 := 2");
  Fails("x := )");
  Fails("p(");
  Fails("p(1");
  Fails("IF a x END");
  Fails("IF a THEN x := 1");
  Fails("IF THEN END");
  Fails("IF a THEN ELSIF END");
  Fails("IF a THEN ELSE");
  Fails("CASE x OF 1 a END");
  Fails("CASE x OF 1: a := 1 END");
  Fails("CASE OF ELSE END");
  Fails("CASE x ELSE END");
  Fails("CASE x OF 1: ELSE");
  Fails("CASE x OF 1,: ELSE END");
  Fails("WHILE a END");
  Fails("WHILE a DO");
  Fails("WHILE DO END");
  Fails("REPEAT x := 1");
  Fails("REPEAT UNTIL");
  Fails("FOR := 1 TO 2 DO END");
  Fails("FOR i = 1 TO 2 DO END");
  Fails("FOR i := 1 DO END");
  Fails("FOR i := 1 TO 2 BY DO END");
  Fails("FOR i := 1 TO 2 DO");
  Fails("FOR a.b := 1 TO 2 DO END");
  Fails("RETURN )");
  Fails("$");
  Fails("x := 1 $");
  FailsAt("x := ;", 1, 6);
  FailsAt("1 := 2", 1, 1);
  FailsAt("IF a THEN", 1, 10);
  FailsAt("CASE x OF 1: a := 1 END", 1, 21);

  (* после остановки всё тихо *)
  Start("x := ;");
  root := ParseStmt.Seq(p);
  ASSERT(PState.Failed(p) & (Diag.Errors(d) = 1));
  root := ParseStmt.Seq(p);
  ASSERT(root = Ast.NoNode);
  first := Ast.NoNode; last := Ast.NoNode;
  ParseStmt.AppendAnnots(p, first, last);
  ASSERT((first = Ast.NoNode) & (Diag.Errors(d) = 1));

  Out.String("ParseStmtTest: OK"); Out.Ln
END ParseStmtTest.
