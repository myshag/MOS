(*@ module: ParseExprTest
    kind: test
    purpose: Тесты контракта ParseExpr.
*)
module ParseExprTest;

import Ast, AstShow, Diag, Out, ParseExpr, PState, Scan, Strings;

var
  bad: integer;
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  s: array 4096 of char;
  text: array 4096 of char;
  root, i: integer;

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

(*@ purpose: Проверить, что выражение src разобрано без ошибок до конца текста и
      даёт представление expected.
    modifies: state
*)
procedure Check(src, expected: array of char);
begin
  Start(src);
  root := ParseExpr.Expr(p);
  assert(~PState.Failed(p));
  assert(PState.Kind(p) = Scan.Eof);
  assert(Diag.Errors(d) = 0);
  AstShow.Render(t, root, s);
  assert(s = expected)
end Check;

(*@ purpose: Проверить, что разбор выражения src остановлен ровно одной ошибкой.
    modifies: state
*)
procedure Fails(src: array of char);
begin
  Start(src);
  root := ParseExpr.Expr(p);
  assert(PState.Failed(p));
  assert(Diag.Errors(d) = 1)
end Fails;

(*@ purpose: Проверить, что Fails с ошибкой в позиции (line, col).
    modifies: state
*)
procedure FailsAt(src: array of char; line, col: integer);
begin
  Fails(src);
  assert((Diag.Line(d, 0) = line) & (Diag.Col(d, 0) = col))
end FailsAt;

(*@ purpose: Проверить, что выражение src разобрано, но в тексте остались лексемы.
    modifies: state
*)
procedure Leftover(src, expected: array of char);
begin
  Start(src);
  root := ParseExpr.Expr(p);
  assert(~PState.Failed(p));
  assert(PState.Kind(p) # Scan.Eof);
  AstShow.Render(t, root, s);
  assert(s = expected)
end Leftover;

(*@ purpose: Склеить представления элементов списка, начиная с n, через " | ".
    modifies: s
*)
procedure ShowItems(n: integer; var out: array of char);
  var item: array 256 of char;
begin
  out[0] := 0X;
  (*@ invariant -: out -- представления элементов до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    AstShow.Render(t, n, item);
    if out[0] # 0X then Strings.Append(" | ", out) end;
    Strings.Append(item, out);
    n := Ast.Next(t, n)
  end
end ShowItems;

(*@ purpose: Проверить, что разбор src остановлен ошибкой с текстом msg; несовпадение
      печатается и считается в bad.
    modifies: state
*)
procedure FailsWith(src, msg: array of char);
  var m: array Diag.MaxText of char;
begin
  Start(src);
  root := ParseExpr.Expr(p);
  m[0] := 0X;
  if Diag.Errors(d) >= 1 then Diag.GetText(d, 0, m) end;
  if ~PState.Failed(p) or (Diag.Errors(d) # 1) or (m # msg) then
    Out.String("FailsWith: "); Out.String(src); Out.String(" -> "); Out.String(m); Out.Ln;
    inc(bad)
  end
end FailsWith;

begin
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
  Check("nil", "nil");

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
  Leftover("f(x)(y)", "(call f x)");

  (* приоритеты и ассоциативность *)
  Check("a + b * c", "(+ a (* b c))");
  Check("a * b + c", "(+ (* a b) c)");
  Check("a - b - c", "(- (- a b) c)");
  Check("a / b div c mod d", "(mod (div (/ a b) c) d)");
  Check("a or b & c", "(or a (& b c))");
  Check("a & b or c", "(or (& a b) c)");
  Check("a + b or c", "(or (+ a b) c)");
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
  Check("a in s", "(in a s)");
  Check("a + 1 = b * 2", "(= (+ a 1) (* b 2))");

  (* множества *)
  Check("{}", "(set)");
  Check("{1}", "(set (.. 1))");
  Check("{1, 3..5}", "(set (.. 1) (.. 3 5))");
  Check("{a, b + 1}", "(set (.. a) (.. (+ b 1)))");

  (* пробелы, комментарии, аннотации, переводы строк *)
  Check("  a`  +  b  ", "(+ a b)");
  Check("a (* c *) + b", "(+ a b)");
  FailsWith("a (*@ x: y *) + b", "annotation is not allowed here");
  FailsWith("f((*@ x *) 1)", "annotation is not allowed here");
  assert(PState.PendingCount(p) = 0);

  (* позиции узлов: операции и вызовы -- в месте знака *)
  Start("x + y");
  root := ParseExpr.Expr(p);
  assert((Ast.Line(t, root) = 1) & (Ast.Col(t, root) = 3));
  assert(Ast.Count(t) = 4);
  Start("f(x)");
  root := ParseExpr.Expr(p);
  assert((Ast.Kind(t, root) = Ast.NCall) & (Ast.Col(t, root) = 2));
  Start("a.b");
  root := ParseExpr.Expr(p);
  assert((Ast.Kind(t, root) = Ast.NSelect) & (Ast.Col(t, root) = 2));
  Start("a`  b");
  root := ParseExpr.Expr(p);
  assert(Ast.Count(t) = 2);

  (* глубокая вложенность и длинные цепочки *)
  for i := 0 to 499 do text[i] := "(" end;
  text[500] := "x";
  for i := 501 to 1000 do text[i] := ")" end;
  text[1001] := 0X;
  Check(text, "x");
  text[0] := 0X;
  for i := 1 to 300 do Strings.Append("a+", text) end;
  Strings.Append("b", text);
  Start(text);
  root := ParseExpr.Expr(p);
  assert(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  assert(Ast.Count(t) = 602);

  (* Designator не принимает скобку вызова *)
  Start("f(x)");
  root := ParseExpr.Designator(p);
  assert(PState.Kind(p) = Scan.LParen);
  AstShow.Render(t, root, s);
  assert(s = "f");
  Start("a.b[i]^ := 1");
  root := ParseExpr.Designator(p);
  assert(PState.Kind(p) = Scan.Becomes);
  AstShow.Render(t, root, s);
  assert(s = "(^ ([] (. a b) i))");

  (* ExprList *)
  Start("a, b + 1, c(x)");
  root := ParseExpr.ExprList(p);
  assert(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  ShowItems(root, s);
  assert(s = "a | (+ b 1) | (call c x)");
  Start("a");
  root := ParseExpr.ExprList(p);
  ShowItems(root, s);
  assert(s = "a");
  Start("a, b )");
  root := ParseExpr.ExprList(p);
  assert(PState.Kind(p) = Scan.RParen);

  (* Qualident *)
  Start("T");
  root := ParseExpr.Qualident(p);
  AstShow.Render(t, root, s);
  assert(s = "T");
  Start("M.T x");
  root := ParseExpr.Qualident(p);
  AstShow.Render(t, root, s);
  assert(s = "M.T");
  assert(Ast.Kind(t, root) = Ast.NIdent);
  assert(Ast.Child(t, root, 0) # Ast.NoNode);
  assert(PState.Kind(p) = Scan.Ident);
  Start("M.");
  root := ParseExpr.Qualident(p);
  assert(PState.Failed(p) & (Diag.Errors(d) = 1));
  Diag.GetText(d, 0, s); assert(s = "identifier expected");
  Start("1");
  root := ParseExpr.Qualident(p);
  assert(PState.Failed(p) & (Diag.Errors(d) = 1));
  Diag.GetText(d, 0, s); assert(s = "identifier expected");
  Start("M.T");
  root := ParseExpr.Qualident(p);
  assert(~PState.Failed(p));
  Start("a.b.c");
  root := ParseExpr.Qualident(p);
  assert(~PState.Failed(p) & (PState.Kind(p) = Scan.Dot));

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
  Fails("of");
  Fails("a = ");
  Fails("a in");
  Fails("~");
  Fails("-");
  Fails("a or");
  Fails("a & & b");
  Fails("a is T");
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
  assert(Diag.Errors(d) = 1);
  assert(PState.Kind(p) = Scan.Eof);

  (* после остановки ничего не создаётся и всё тихо *)
  Start("a + )");
  root := ParseExpr.Expr(p);
  assert(PState.Failed(p));
  assert(Diag.Errors(d) = 1);
  root := ParseExpr.Expr(p);
  root := ParseExpr.Designator(p);
  root := ParseExpr.ExprList(p);
  root := ParseExpr.Qualident(p);
  assert(Diag.Errors(d) = 1);
  assert(Ast.Count(t) <= 4);


  (* текст каждой ошибки разбора *)
  bad := 0;
  FailsWith("(a + b", ") expected");
  FailsWith("f(a, b", ") expected");
  FailsWith("a[1", "] expected");
  FailsWith("{1, 2", "} expected");
  FailsWith("a + ", "expression expected");
  FailsWith("a.", "field name expected");
  FailsWith("a is T", "is is not supported");
  Start("1"); root := ParseExpr.Qualident(p);
  assert(PState.Failed(p) & (Diag.Errors(d) = 1));
  Diag.GetText(d, 0, s); assert(s = "identifier expected");
  Start("1"); root := ParseExpr.Designator(p);
  assert(PState.Failed(p) & (Diag.Errors(d) = 1));
  Diag.GetText(d, 0, s); assert(s = "identifier expected");
  assert(bad = 0);
  Out.String("ParseExprTest: OK"); Out.Ln
end ParseExprTest.
