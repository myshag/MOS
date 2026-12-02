(*@ module: PStateTest
    kind: test
    purpose: Тесты контракта PState.
*)
module PStateTest;

import Ast, Diag, Out, PState, Scan;

var
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  s: array 4200 of char;
  big: array 8000 of char;
  i, n, m, first, last, k: integer;

(*@ purpose: Начать разбор text с новыми деревом и диагностиками; знак ` -- перевод строки.
    modifies: state
*)
procedure Start(text: array of char);
  var j: integer;
begin
  for j := 0 to len(text) - 1 do
    if text[j] = "`" then text[j] := 0AX end
  end;
  t := Ast.New();
  d := Diag.New();
  p := PState.New(text, t, d)
end Start;

begin
  (* пустой текст *)
  Start("");
  assert(PState.Kind(p) = Scan.Eof);
  assert(~PState.Failed(p));
  assert(PState.Remaining(p) = 0);
  assert(PState.Position(p) = 0);
  assert(PState.Tree(p) = t);
  PState.Next(p);
  assert(PState.Kind(p) = Scan.Eof);
  assert(~PState.Failed(p));
  assert(Diag.Total(d) = 0);

  (* поток лексем, позиции, Remaining *)
  Start("a`  b ;");
  assert(PState.Kind(p) = Scan.Ident);
  assert((PState.Line(p) = 1) & (PState.Col(p) = 1) & (PState.Position(p) = 0));
  assert(PState.Remaining(p) = 7);
  PState.Next(p);
  assert(PState.Kind(p) = Scan.Ident);
  assert((PState.Line(p) = 2) & (PState.Col(p) = 3) & (PState.Position(p) = 4));
  assert(PState.Remaining(p) = 3);
  PState.Next(p);
  assert(PState.Kind(p) = Scan.Semicolon);
  PState.Next(p);
  assert(PState.Kind(p) = Scan.Eof);
  assert(PState.Remaining(p) = 0);
  assert(~PState.Failed(p));

  (* Accept и Expect *)
  Start("a ; b");
  assert(~PState.Accept(p, Scan.Semicolon));
  assert(PState.Kind(p) = Scan.Ident);
  assert(PState.Accept(p, Scan.Ident));
  assert(PState.Accept(p, Scan.Semicolon));
  PState.Expect(p, Scan.Ident, "identifier expected");
  assert(~PState.Failed(p));
  assert(PState.Kind(p) = Scan.Eof);
  Start("a ; b");
  PState.Expect(p, Scan.Ident, "identifier expected");
  PState.Expect(p, Scan.Comma, "comma expected");
  assert(PState.Failed(p));
  assert(PState.Kind(p) = Scan.Eof);
  assert(Diag.Errors(d) = 1);
  assert((Diag.Line(d, 0) = 1) & (Diag.Col(d, 0) = 3));
  assert(PState.Remaining(p) = 0);

  (* после ошибки: всё безопасно и молчит *)
  PState.Next(p);
  PState.Fail(p, "again");
  PState.Expect(p, Scan.Ident, "again");
  assert(~PState.Accept(p, Scan.Ident));
  assert(Diag.Errors(d) = 1);
  assert(PState.Mk(p, Ast.NNil, 1, 1) = Ast.NoNode);
  assert(Ast.Count(t) = 1);
  first := Ast.NoNode; last := Ast.NoNode;
  PState.Link(p, first, last, Ast.NoNode);
  assert((first = Ast.NoNode) & (last = Ast.NoNode));
  PState.TakeAnnots(p, first, last);
  assert((first = Ast.NoNode) & (last = Ast.NoNode));

  (* Fail на живом разборе *)
  Start("a b");
  PState.Fail(p, "stop");
  assert(PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  assert((Diag.Line(d, 0) = 1) & (Diag.Col(d, 0) = 1));

  (* ошибочная лексема: молчаливая остановка, диагностику добавил сканер *)
  Start("$");
  assert(PState.Failed(p));
  assert(PState.Kind(p) = Scan.Eof);
  assert(Diag.Errors(d) = 1);
  PState.Fail(p, "more");
  assert(Diag.Errors(d) = 1);
  Start("a $ b");
  PState.Next(p);
  assert(PState.Failed(p));
  assert(Diag.Errors(d) = 1);

  (* значения лексем *)
  Start("0FFH 41X 123");
  assert(PState.IntValue(p) = 255);
  PState.Next(p);
  assert((PState.Kind(p) = Scan.Char) & (PState.IntValue(p) = 65));
  PState.Next(p);
  assert(PState.IntValue(p) = 123);

  (* строки лексем *)
  Start("foo 1.5 'abc' bar");
  n := PState.LexemeStr(p);
  assert(n = 0);
  PState.Next(p);
  m := PState.LexemeStr(p);
  assert(m = 1);
  PState.Next(p);
  assert(PState.LexemeStr(p) = 2);
  Ast.GetString(t, 0, s); assert(s = "foo");
  Ast.GetString(t, 1, s); assert(s = "1.5");
  Ast.GetString(t, 2, s); assert(s = "abc");
  assert(~PState.Failed(p));

  (* узлы и списки *)
  Start("x");
  n := PState.Mk(p, Ast.NNil, 4, 5);
  assert(n = 1);
  assert((Ast.Kind(t, n) = Ast.NNil) & (Ast.Line(t, n) = 4) & (Ast.Col(t, n) = 5));
  first := Ast.NoNode; last := Ast.NoNode;
  PState.Link(p, first, last, n);
  assert((first = n) & (last = n));
  m := PState.Mk(p, Ast.NIntLit, 1, 1);
  PState.Link(p, first, last, m);
  assert((first = n) & (last = m));
  assert(Ast.Next(t, n) = m);
  PState.Link(p, first, last, Ast.NoNode);
  assert((first = n) & (last = m));
  k := PState.Mk(p, Ast.NNil, 1, 1);
  PState.Link(p, first, last, k);
  assert((Ast.Next(t, m) = k) & (last = k));

  (* узлы кончились: остановка *)
  Start("x");
  for i := 2 to Ast.MaxNodes do assert(Ast.Add(t, Ast.NNil, 1, 1) = i - 1) end;
  assert(Ast.Full(t));
  assert(PState.Mk(p, Ast.NNil, 1, 1) = Ast.NoNode);
  assert(PState.Failed(p));
  assert(Diag.Errors(d) = 1);
  Diag.GetText(d, 0, s); assert(s = "too many nodes");

  (* строки кончились: остановка *)
  Start("x");
  for i := 0 to 4000 - 2 do s[i] := "a" end;
  s[4000 - 1] := 0X;
  for i := 1 to Ast.MaxStringBytes div 4000 do k := Ast.AddString(t, s) end;
  assert(~Ast.CanAddString(t, "x"));
  assert(PState.LexemeStr(p) = Ast.NoStr);
  assert(PState.Failed(p));
  Diag.GetText(d, 0, s); assert(s = "too many strings");

  (* аннотации: пропуск, очередь, TakeAnnots *)
  Start("(*@ pre 1: a *) (*@ pre 2: b *)`  x (*@ post 3: c *) y");
  assert(PState.Kind(p) = Scan.Ident);
  assert(PState.PendingCount(p) = 2);
  assert(~PState.Failed(p));
  PState.TakeAnnots(p, first, last);
  assert((first = 1) & (last = 2));
  assert(Ast.Kind(t, 1) = Ast.NAnnot);
  assert(Ast.Next(t, 1) = 2);
  assert(Ast.Next(t, 2) = Ast.NoNode);
  assert((Ast.Line(t, 1) = 1) & (Ast.Col(t, 1) = 1));
  assert((Ast.Line(t, 2) = 1) & (Ast.Col(t, 2) = 17));
  Ast.GetString(t, Ast.Str(t, 1), s); assert(s = " pre 1: a ");
  Ast.GetString(t, Ast.Str(t, 2), s); assert(s = " pre 2: b ");
  assert(PState.PendingCount(p) = 0);
  PState.TakeAnnots(p, first, last);
  assert((first = Ast.NoNode) & (last = Ast.NoNode));
  PState.Next(p);
  assert(PState.Kind(p) = Scan.Ident);
  assert(PState.PendingCount(p) = 1);
  assert((PState.Line(p) = 2) & (PState.Col(p) = 22));
  PState.TakeAnnots(p, first, last);
  assert((first = 3) & (last = 3));
  PState.Next(p);
  assert(PState.Kind(p) = Scan.Eof);
  assert(~PState.Failed(p));

  (* не забранная аннотация перед лексемой: переход дальше -- ошибка в позиции аннотации *)
  Start("x`  (*@ a *) y z");
  PState.Next(p);
  assert((PState.Kind(p) = Scan.Ident) & (PState.PendingCount(p) = 1));
  PState.Next(p);
  assert(PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  assert((Diag.Errors(d) = 1) & (Diag.Line(d, 0) = 2) & (Diag.Col(d, 0) = 3));
  Diag.GetText(d, 0, s); assert(s = "annotation is not allowed here");

  (* аннотация в конце текста; только аннотации *)
  Start("x (*@ a: b *)");
  PState.Next(p);
  assert(PState.Kind(p) = Scan.Eof);
  assert(PState.PendingCount(p) = 1);
  Start("(*@ a: b *)");
  assert(PState.Kind(p) = Scan.Eof);
  assert(PState.PendingCount(p) = 1);
  assert(~PState.Failed(p));

  (* границы очереди: MaxPending допустимо, больше -- ошибка *)
  for i := 0 to len(big) - 1 do big[i] := " " end;
  big[len(big) - 1] := 0X;
  n := 0;
  for i := 1 to PState.MaxPending do
    big[n] := "("; big[n + 1] := "*"; big[n + 2] := "@"; big[n + 3] := " "; big[n + 4] := "*";
    big[n + 5] := ")"; n := n + 6
  end;
  big[n] := "x"; big[n + 1] := 0X;
  Start(big);
  assert(~PState.Failed(p));
  assert(PState.PendingCount(p) = PState.MaxPending);
  big[n] := "("; big[n + 1] := "*"; big[n + 2] := "@"; big[n + 3] := " "; big[n + 4] := "*";
  big[n + 5] := ")"; big[n + 6] := "x"; big[n + 7] := 0X;
  Start(big);
  assert(PState.Failed(p));
  assert(Diag.Errors(d) = 1);
  Diag.GetText(d, 0, s); assert(s = "too many annotations");

  (* незакрытый комментарий: ошибка сканера, разбор без второго сообщения *)
  Start("x (* abc");
  PState.Next(p);
  assert(PState.Kind(p) = Scan.Eof);
  assert(Diag.Errors(d) = 1);

  Out.String("PStateTest: OK"); Out.Ln
end PStateTest.
