(*@ module: PStateTest
    kind: test
    purpose: Тесты контракта PState.
*)
MODULE PStateTest;

IMPORT Ast, Diag, Out, PState, Scan;

VAR
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  s: ARRAY 4200 OF CHAR;
  big: ARRAY 8000 OF CHAR;
  i, n, m, first, last, k: INTEGER;

(*@ purpose: Начать разбор text с новыми деревом и диагностиками; знак ` -- перевод строки.
    modifies: state
*)
PROCEDURE Start(text: ARRAY OF CHAR);
  VAR j: INTEGER;
BEGIN
  FOR j := 0 TO LEN(text) - 1 DO
    IF text[j] = "`" THEN text[j] := 0AX END
  END;
  t := Ast.New();
  d := Diag.New();
  p := PState.New(text, t, d)
END Start;

BEGIN
  (* пустой текст *)
  Start("");
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(~PState.Failed(p));
  ASSERT(PState.Remaining(p) = 0);
  ASSERT(PState.Position(p) = 0);
  ASSERT(PState.Tree(p) = t);
  PState.Next(p);
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(~PState.Failed(p));
  ASSERT(Diag.Total(d) = 0);

  (* поток лексем, позиции, Remaining *)
  Start("a`  b ;");
  ASSERT(PState.Kind(p) = Scan.Ident);
  ASSERT((PState.Line(p) = 1) & (PState.Col(p) = 1) & (PState.Position(p) = 0));
  ASSERT(PState.Remaining(p) = 7);
  PState.Next(p);
  ASSERT(PState.Kind(p) = Scan.Ident);
  ASSERT((PState.Line(p) = 2) & (PState.Col(p) = 3) & (PState.Position(p) = 4));
  ASSERT(PState.Remaining(p) = 3);
  PState.Next(p);
  ASSERT(PState.Kind(p) = Scan.Semicolon);
  PState.Next(p);
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(PState.Remaining(p) = 0);
  ASSERT(~PState.Failed(p));

  (* Accept и Expect *)
  Start("a ; b");
  ASSERT(~PState.Accept(p, Scan.Semicolon));
  ASSERT(PState.Kind(p) = Scan.Ident);
  ASSERT(PState.Accept(p, Scan.Ident));
  ASSERT(PState.Accept(p, Scan.Semicolon));
  PState.Expect(p, Scan.Ident, "identifier expected");
  ASSERT(~PState.Failed(p));
  ASSERT(PState.Kind(p) = Scan.Eof);
  Start("a ; b");
  PState.Expect(p, Scan.Ident, "identifier expected");
  PState.Expect(p, Scan.Comma, "comma expected");
  ASSERT(PState.Failed(p));
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(Diag.Errors(d) = 1);
  ASSERT((Diag.Line(d, 0) = 1) & (Diag.Col(d, 0) = 3));
  ASSERT(PState.Remaining(p) = 0);

  (* после ошибки: всё безопасно и молчит *)
  PState.Next(p);
  PState.Fail(p, "again");
  PState.Expect(p, Scan.Ident, "again");
  ASSERT(~PState.Accept(p, Scan.Ident));
  ASSERT(Diag.Errors(d) = 1);
  ASSERT(PState.Mk(p, Ast.NNil, 1, 1) = Ast.NoNode);
  ASSERT(Ast.Count(t) = 1);
  first := Ast.NoNode; last := Ast.NoNode;
  PState.Link(p, first, last, Ast.NoNode);
  ASSERT((first = Ast.NoNode) & (last = Ast.NoNode));
  PState.TakeAnnots(p, first, last);
  ASSERT((first = Ast.NoNode) & (last = Ast.NoNode));

  (* Fail на живом разборе *)
  Start("a b");
  PState.Fail(p, "stop");
  ASSERT(PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  ASSERT((Diag.Line(d, 0) = 1) & (Diag.Col(d, 0) = 1));

  (* ошибочная лексема: молчаливая остановка, диагностику добавил сканер *)
  Start("$");
  ASSERT(PState.Failed(p));
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(Diag.Errors(d) = 1);
  PState.Fail(p, "more");
  ASSERT(Diag.Errors(d) = 1);
  Start("a $ b");
  PState.Next(p);
  ASSERT(PState.Failed(p));
  ASSERT(Diag.Errors(d) = 1);

  (* значения лексем *)
  Start("0FFH 41X 123");
  ASSERT(PState.IntValue(p) = 255);
  PState.Next(p);
  ASSERT((PState.Kind(p) = Scan.Char) & (PState.IntValue(p) = 65));
  PState.Next(p);
  ASSERT(PState.IntValue(p) = 123);

  (* строки лексем *)
  Start("foo 1.5 'abc' bar");
  n := PState.LexemeStr(p);
  ASSERT(n = 0);
  PState.Next(p);
  m := PState.LexemeStr(p);
  ASSERT(m = 1);
  PState.Next(p);
  ASSERT(PState.LexemeStr(p) = 2);
  Ast.GetString(t, 0, s); ASSERT(s = "foo");
  Ast.GetString(t, 1, s); ASSERT(s = "1.5");
  Ast.GetString(t, 2, s); ASSERT(s = "abc");
  ASSERT(~PState.Failed(p));

  (* узлы и списки *)
  Start("x");
  n := PState.Mk(p, Ast.NNil, 4, 5);
  ASSERT(n = 1);
  ASSERT((Ast.Kind(t, n) = Ast.NNil) & (Ast.Line(t, n) = 4) & (Ast.Col(t, n) = 5));
  first := Ast.NoNode; last := Ast.NoNode;
  PState.Link(p, first, last, n);
  ASSERT((first = n) & (last = n));
  m := PState.Mk(p, Ast.NIntLit, 1, 1);
  PState.Link(p, first, last, m);
  ASSERT((first = n) & (last = m));
  ASSERT(Ast.Next(t, n) = m);
  PState.Link(p, first, last, Ast.NoNode);
  ASSERT((first = n) & (last = m));
  k := PState.Mk(p, Ast.NNil, 1, 1);
  PState.Link(p, first, last, k);
  ASSERT((Ast.Next(t, m) = k) & (last = k));

  (* узлы кончились: остановка *)
  Start("x");
  FOR i := 2 TO Ast.MaxNodes DO ASSERT(Ast.Add(t, Ast.NNil, 1, 1) = i - 1) END;
  ASSERT(Ast.Full(t));
  ASSERT(PState.Mk(p, Ast.NNil, 1, 1) = Ast.NoNode);
  ASSERT(PState.Failed(p));
  ASSERT(Diag.Errors(d) = 1);

  (* аннотации: пропуск, очередь, TakeAnnots *)
  Start("(*@ pre 1: a *) (*@ pre 2: b *)`  x (*@ post 3: c *) y");
  ASSERT(PState.Kind(p) = Scan.Ident);
  ASSERT(PState.PendingCount(p) = 2);
  ASSERT(~PState.Failed(p));
  PState.TakeAnnots(p, first, last);
  ASSERT((first = 1) & (last = 2));
  ASSERT(Ast.Kind(t, 1) = Ast.NAnnot);
  ASSERT(Ast.Next(t, 1) = 2);
  ASSERT(Ast.Next(t, 2) = Ast.NoNode);
  ASSERT((Ast.Line(t, 1) = 1) & (Ast.Col(t, 1) = 1));
  ASSERT((Ast.Line(t, 2) = 1) & (Ast.Col(t, 2) = 17));
  Ast.GetString(t, Ast.Str(t, 1), s); ASSERT(s = " pre 1: a ");
  Ast.GetString(t, Ast.Str(t, 2), s); ASSERT(s = " pre 2: b ");
  ASSERT(PState.PendingCount(p) = 0);
  PState.TakeAnnots(p, first, last);
  ASSERT((first = Ast.NoNode) & (last = Ast.NoNode));
  PState.Next(p);
  ASSERT(PState.Kind(p) = Scan.Ident);
  ASSERT(PState.PendingCount(p) = 1);
  ASSERT((PState.Line(p) = 2) & (PState.Col(p) = 22));
  PState.Next(p);
  ASSERT(PState.Kind(p) = Scan.Eof);
  PState.TakeAnnots(p, first, last);
  ASSERT((first = 3) & (last = 3));

  (* аннотация в конце текста; только аннотации *)
  Start("x (*@ a: b *)");
  PState.Next(p);
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(PState.PendingCount(p) = 1);
  Start("(*@ a: b *)");
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(PState.PendingCount(p) = 1);
  ASSERT(~PState.Failed(p));

  (* границы очереди: MaxPending допустимо, больше -- ошибка *)
  FOR i := 0 TO LEN(big) - 1 DO big[i] := " " END;
  big[LEN(big) - 1] := 0X;
  n := 0;
  FOR i := 1 TO PState.MaxPending DO
    big[n] := "("; big[n + 1] := "*"; big[n + 2] := "@"; big[n + 3] := " "; big[n + 4] := "*";
    big[n + 5] := ")"; n := n + 6
  END;
  big[n] := "x"; big[n + 1] := 0X;
  Start(big);
  ASSERT(~PState.Failed(p));
  ASSERT(PState.PendingCount(p) = PState.MaxPending);
  big[n] := "("; big[n + 1] := "*"; big[n + 2] := "@"; big[n + 3] := " "; big[n + 4] := "*";
  big[n + 5] := ")"; big[n + 6] := "x"; big[n + 7] := 0X;
  Start(big);
  ASSERT(PState.Failed(p));
  ASSERT(Diag.Errors(d) = 1);

  (* незакрытый комментарий: ошибка сканера, разбор без второго сообщения *)
  Start("x (* abc");
  PState.Next(p);
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(Diag.Errors(d) = 1);

  Out.String("PStateTest: OK"); Out.Ln
END PStateTest.
