(*@ module: ParseExprTest
    kind: test
    purpose: Тесты контракта ParseExpr.
*)
MODULE ParseExprTest;

IMPORT Ast, AstShow, Diag, Out, ParseExpr, PState, Scan, Strings;

VAR
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  s: ARRAY 4096 OF CHAR;
  text: ARRAY 4096 OF CHAR;
  root, i: INTEGER;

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

(*@ purpose: Проверить, что выражение src разобрано без ошибок до конца текста и
      даёт представление expected.
    modifies: state
*)
PROCEDURE Check(src, expected: ARRAY OF CHAR);
BEGIN
  Start(src);
  root := ParseExpr.Expr(p);
  ASSERT(~PState.Failed(p));
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(Diag.Errors(d) = 0);
  AstShow.Render(t, root, s);
  ASSERT(s = expected)
END Check;

(*@ purpose: Проверить, что разбор выражения src остановлен ровно одной ошибкой.
    modifies: state
*)
PROCEDURE Fails(src: ARRAY OF CHAR);
BEGIN
  Start(src);
  root := ParseExpr.Expr(p);
  ASSERT(PState.Failed(p));
  ASSERT(Diag.Errors(d) = 1)
END Fails;

(*@ purpose: Проверить, что Fails с ошибкой в позиции (line, col).
    modifies: state
*)
PROCEDURE FailsAt(src: ARRAY OF CHAR; line, col: INTEGER);
BEGIN
  Fails(src);
  ASSERT((Diag.Line(d, 0) = line) & (Diag.Col(d, 0) = col))
END FailsAt;

(*@ purpose: Проверить, что выражение src разобрано, но в тексте остались лексемы.
    modifies: state
*)
PROCEDURE Leftover(src, expected: ARRAY OF CHAR);
BEGIN
  Start(src);
  root := ParseExpr.Expr(p);
  ASSERT(~PState.Failed(p));
  ASSERT(PState.Kind(p) # Scan.Eof);
  AstShow.Render(t, root, s);
  ASSERT(s = expected)
END Leftover;

(*@ purpose: Склеить представления элементов списка, начиная с n, через " | ".
    modifies: s
*)
PROCEDURE ShowItems(n: INTEGER; VAR out: ARRAY OF CHAR);
  VAR item: ARRAY 256 OF CHAR;
BEGIN
  out[0] := 0X;
  (*@ invariant -: out -- представления элементов до n
      variant: Ast.Count(t) - n
  *)
  WHILE n # Ast.NoNode DO
    AstShow.Render(t, n, item);
    IF out[0] # 0X THEN Strings.Append(" | ", out) END;
    Strings.Append(item, out);
    n := Ast.Next(t, n)
  END
END ShowItems;

BEGIN
  (* литералы *)
  Check("42", "42");
  Check("0", "0");
  Check("0FFH", "255");
  Check("41X", "#65");
  Check("1.5", "1.5");
  Check("1.5E3", "1.5E3");
  Check("'ab'", '"ab"');
  Check('"x y"', '"x y"');
  Check("''", '""');
  Check("NIL", "nil");

  (* имена и обозначения *)
  Check("x", "x");
  Check("M.x", "(. M x)");
  Check("a.b.c", "(. (. a b) c)");
  Check("a[i]", "([] a i)");
  Check("a[i, j]", "([] a i j)");
  Check("p^", "(^ p)");
  Check("p^.next^.v", "(. (^ (. (^ p) next)) v)");
  Check("a[i].f[j]", "([] (. ([] a i) f) j)");

  (* вызовы *)
  Check("f()", "(call f)");
  Check("f(x)", "(call f x)");
  Check("f(x, y + 1)", "(call f x (+ y 1))");
  Check("M.f(x)", "(call (. M f) x)");
  Check("f(g(x))", "(call f (call g x))");
  Check("a[i](x)", "(call ([] a i) x)");
  Check("f(x)(y)", "(call (call f x) y)");

  (* приоритеты и ассоциативность *)
  Check("a + b * c", "(+ a (* b c))");
  Check("a * b + c", "(+ (* a b) c)");
  Check("a - b - c", "(- (- a b) c)");
  Check("a / b DIV c MOD d", "(mod (div (/ a b) c) d)");
  Check("a OR b & c", "(or a (& b c))");
  Check("a & b OR c", "(or (& a b) c)");
  Check("a + b OR c", "(or (+ a b) c)");
  Check("-a + b", "(+ (- a) b)");
  Check("-a * b", "(- (* a b))");
  Check("+a", "(+ a)");
  Check("~a", "(~ a)");
  Check("~a & b", "(& (~ a) b)");
  Check("~~a", "(~ (~ a))");
  Check("(a + b) * c", "(* (+ a b) c)");
  Check("((a))", "a");

  (* отношения *)
  Check("a = b", "(= a b)");
  Check("a # b", "(# a b)");
  Check("a < b + 1", "(< a (+ b 1))");
  Check("a <= b", "(<= a b)");
  Check("a > b", "(> a b)");
  Check("a >= b", "(>= a b)");
  Check("a IN s", "(in a s)");
  Check("a + 1 = b * 2", "(= (+ a 1) (* b 2))");

  (* множества *)
  Check("{}", "(set)");
  Check("{1}", "(set (.. 1))");
  Check("{1, 3..5}", "(set (.. 1) (.. 3 5))");
  Check("{a, b + 1}", "(set (.. a) (.. (+ b 1)))");

  (* пробелы, комментарии, аннотации, переводы строк *)
  Check("  a`  +  b  ", "(+ a b)");
  Check("a (* c *) + b", "(+ a b)");
  Check("a (*@ x: y *) + b", "(+ a b)");
  ASSERT(PState.PendingCount(p) = 1);

  (* позиции узлов: операции и вызовы -- в месте знака *)
  Start("x + y");
  root := ParseExpr.Expr(p);
  ASSERT((Ast.Line(t, root) = 1) & (Ast.Col(t, root) = 3));
  ASSERT(Ast.Count(t) = 4);
  Start("f(x)");
  root := ParseExpr.Expr(p);
  ASSERT((Ast.Kind(t, root) = Ast.NCall) & (Ast.Col(t, root) = 2));
  Start("a.b");
  root := ParseExpr.Expr(p);
  ASSERT((Ast.Kind(t, root) = Ast.NSelect) & (Ast.Col(t, root) = 2));
  Start("a`  b");
  root := ParseExpr.Expr(p);
  ASSERT(Ast.Count(t) = 2);

  (* глубокая вложенность и длинные цепочки *)
  FOR i := 0 TO 499 DO text[i] := "(" END;
  text[500] := "x";
  FOR i := 501 TO 1000 DO text[i] := ")" END;
  text[1001] := 0X;
  Check(text, "x");
  text[0] := 0X;
  FOR i := 1 TO 300 DO Strings.Append("a+", text) END;
  Strings.Append("b", text);
  Start(text);
  root := ParseExpr.Expr(p);
  ASSERT(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  ASSERT(Ast.Count(t) = 602);

  (* Designator не принимает скобку вызова *)
  Start("f(x)");
  root := ParseExpr.Designator(p);
  ASSERT(PState.Kind(p) = Scan.LParen);
  AstShow.Render(t, root, s);
  ASSERT(s = "f");
  Start("a.b[i]^ := 1");
  root := ParseExpr.Designator(p);
  ASSERT(PState.Kind(p) = Scan.Becomes);
  AstShow.Render(t, root, s);
  ASSERT(s = "(^ ([] (. a b) i))");

  (* ExprList *)
  Start("a, b + 1, c(x)");
  root := ParseExpr.ExprList(p);
  ASSERT(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  ShowItems(root, s);
  ASSERT(s = "a | (+ b 1) | (call c x)");
  Start("a");
  root := ParseExpr.ExprList(p);
  ShowItems(root, s);
  ASSERT(s = "a");
  Start("a, b )");
  root := ParseExpr.ExprList(p);
  ASSERT(PState.Kind(p) = Scan.RParen);

  (* Qualident *)
  Start("T");
  root := ParseExpr.Qualident(p);
  AstShow.Render(t, root, s);
  ASSERT(s = "T");
  Start("M.T x");
  root := ParseExpr.Qualident(p);
  AstShow.Render(t, root, s);
  ASSERT(s = "M.T");
  ASSERT(Ast.Kind(t, root) = Ast.NIdent);
  ASSERT(Ast.Child(t, root, 0) # Ast.NoNode);
  ASSERT(PState.Kind(p) = Scan.Ident);
  Start("M.");
  root := ParseExpr.Qualident(p);
  ASSERT(PState.Failed(p) & (Diag.Errors(d) = 1));
  Start("1");
  root := ParseExpr.Qualident(p);
  ASSERT(PState.Failed(p) & (Diag.Errors(d) = 1));
  Start("M.T");
  root := ParseExpr.Qualident(p);
  ASSERT(~PState.Failed(p));
  Start("a.b.c");
  root := ParseExpr.Qualident(p);
  ASSERT(~PState.Failed(p) & (PState.Kind(p) = Scan.Dot));

  (* остаток текста не потребляется *)
  Leftover("a b", "a");
  Leftover("a..b", "a");
  Leftover("a ; b", "a");
  Leftover("1.5.2", "1.5");
  Leftover("a := b", "a");
  Leftover("a, b", "a");

  (* ошибки: первая ошибка останавливает разбор *)
  Fails("");
  Fails("+");
  Fails("a +");
  Fails("a + )");
  Fails("(a");
  Fails("(a b)");
  Fails("f(x");
  Fails("f(x,)");
  Fails("f(,x)");
  Fails("a[");
  Fails("a[]");
  Fails("a[i");
  Fails("a.");
  Fails("a.1");
  Fails("{1,");
  Fails("{1 2}");
  Fails("{1..}");
  Fails("{");
  Fails(")");
  Fails("OF");
  Fails("a = ");
  Fails("a IN");
  Fails("~");
  Fails("-");
  Fails("a OR");
  Fails("a & & b");
  Fails("a IS T");
  FailsAt("a + )", 1, 5);
  FailsAt("a`  + )", 2, 5);
  FailsAt("(a", 1, 3);
  FailsAt("", 1, 1);
  FailsAt("a.1", 1, 3);

  (* ошибка сканера: одна диагностика, разбор остановлен *)
  Fails("$");
  Fails("a + $");
  Fails("(a + 99999999999999999999)");
  Fails("'abc");
  Start("a (* abc");
  root := ParseExpr.Expr(p);
  ASSERT(Diag.Errors(d) = 1);
  ASSERT(PState.Kind(p) = Scan.Eof);

  (* после остановки ничего не создаётся и всё тихо *)
  Start("a + )");
  root := ParseExpr.Expr(p);
  ASSERT(PState.Failed(p));
  ASSERT(Diag.Errors(d) = 1);
  root := ParseExpr.Expr(p);
  root := ParseExpr.Designator(p);
  root := ParseExpr.ExprList(p);
  root := ParseExpr.Qualident(p);
  ASSERT(Diag.Errors(d) = 1);
  ASSERT(Ast.Count(t) <= 4);

  Out.String("ParseExprTest: OK"); Out.Ln
END ParseExprTest.
