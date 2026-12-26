(*@ module: AstTest
    kind: test
    purpose: Тесты контракта Ast.
*)
module AstTest;

import Ast, Out, Strings;

var
  t: Ast.Tree;
  i, n, m, k, a, b: integer;
  s: array 2048 of char;
  big: array 1001 of char;

begin
  (* пустое дерево *)
  t := Ast.New();
  assert(Ast.Count(t) = 1);
  assert(~Ast.Full(t));
  assert(Ast.StringCount(t) = 0);
  assert(~Ast.IsNode(t, 0));
  assert(~Ast.IsNode(t, 1));
  assert(~Ast.IsNode(t, -1));

  (* первый узел: номер, поля и значения по умолчанию *)
  n := Ast.Add(t, Ast.NNil, 3, 5);
  assert(n = 1);
  assert(Ast.Count(t) = 2);
  assert(Ast.IsNode(t, 1));
  assert(~Ast.IsNode(t, 2));
  assert(Ast.Kind(t, n) = Ast.NNil);
  assert((Ast.Line(t, n) = 3) & (Ast.Col(t, n) = 5));
  assert(Ast.Val(t, n) = 0);
  assert(Ast.Str(t, n) = Ast.NoStr);
  assert(Ast.Next(t, n) = Ast.NoNode);
  for k := 0 to Ast.Children - 1 do assert(Ast.Child(t, n, k) = Ast.NoNode) end;

  (* крайние виды *)
  m := Ast.Add(t, Ast.NModule, 1, 1);
  assert(m = 2);
  assert(Ast.Kind(t, m) = Ast.NModule);
  m := Ast.Add(t, Ast.MaxKind, 1, 1);
  assert(Ast.Kind(t, m) = Ast.MaxKind);

  (* конечная строка *)
  assert(Ast.EndLine(t, n) = 0);
  Ast.SetEndLine(t, n, 12);
  assert(Ast.EndLine(t, n) = 12);
  Ast.SetEndLine(t, n, 0);

  (* число: знак и границы longint *)
  Ast.SetVal(t, n, -7);
  assert(Ast.Val(t, n) = -7);
  Ast.SetVal(t, n, max(longint));
  assert(Ast.Val(t, n) = max(longint));
  Ast.SetVal(t, n, min(longint));
  assert(Ast.Val(t, n) = min(longint));

  (* связи: ребёнок раньше родителя, следующий позже *)
  Ast.SetChild(t, 3, 0, 1);
  Ast.SetChild(t, 3, 3, 2);
  assert(Ast.Child(t, 3, 0) = 1);
  assert(Ast.Child(t, 3, 1) = Ast.NoNode);
  assert(Ast.Child(t, 3, 3) = 2);
  Ast.SetChild(t, 3, 0, Ast.NoNode);
  assert(Ast.Child(t, 3, 0) = Ast.NoNode);
  Ast.SetNext(t, 1, 3);
  assert(Ast.Next(t, 1) = 3);
  Ast.SetNext(t, 1, Ast.NoNode);
  assert(Ast.Next(t, 1) = Ast.NoNode);
  Ast.SetNext(t, 2, 3);
  assert(Ast.Next(t, 2) = 3);
  assert(Ast.Next(t, 3) = Ast.NoNode);

  (* строки *)
  assert(Ast.CanAddString(t, "x"));
  a := Ast.AddString(t, "");
  b := Ast.AddString(t, "abc");
  assert((a = 0) & (b = 1));
  assert(Ast.StringCount(t) = 2);
  assert(Ast.StringLength(t, a) = 0);
  assert(Ast.StringLength(t, b) = 3);
  Ast.GetString(t, a, s);
  assert(s = "");
  Ast.GetString(t, b, s);
  assert(s = "abc");
  Ast.SetStr(t, 1, b);
  assert(Ast.Str(t, 1) = b);
  Ast.SetStr(t, 1, Ast.NoStr);
  assert(Ast.Str(t, 1) = Ast.NoStr);
  Ast.SetStr(t, 2, a);
  assert(Ast.Str(t, 2) = a);
  (* добавление не портит прежних строк *)
  for i := 0 to len(s) - 2 do s[i] := chr(ord("a") + i mod 26) end;
  s[len(s) - 1] := 0X;
  a := Ast.AddString(t, s);
  assert(Ast.StringLength(t, a) = len(s) - 1);
  Ast.GetString(t, b, big);
  assert(big = "abc");
  Ast.GetString(t, a, s);
  assert((s[0] = "a") & (s[26] = "a") & (s[len(s) - 2] = chr(ord("a") + (len(s) - 2) mod 26)));
  (* строка с символами из старших кодов *)
  a := Ast.AddString(t, "Привет");
  Ast.GetString(t, a, s);
  assert(s = "Привет");

  (* рост пула узлов: данные сохраняются *)
  t := Ast.New();
  for i := 1 to 5000 do
    n := Ast.Add(t, Ast.NIntLit, i, i + 1);
    assert(n = i);
    Ast.SetVal(t, n, 2 * i);
    if i > 1 then Ast.SetChild(t, n, 1, i - 1); Ast.SetNext(t, n - 1, n) end
  end;
  assert(Ast.Count(t) = 5001);
  for i := 1 to 5000 do
    assert(Ast.Kind(t, i) = Ast.NIntLit);
    assert((Ast.Line(t, i) = i) & (Ast.Col(t, i) = i + 1));
    assert(Ast.Val(t, i) = 2 * i);
    if i > 1 then
      assert(Ast.Child(t, i, 1) = i - 1);
      assert(Ast.Next(t, i - 1) = i)
    end
  end;
  assert(Ast.Next(t, 5000) = Ast.NoNode);

  (* рост пула строк: тысячи строк разной длины *)
  for i := 0 to 2999 do
    copy("s", s);
    for k := 1 to i mod 40 do Strings.Append("x", s) end;
    assert(Ast.AddString(t, s) = i)
  end;
  assert(Ast.StringCount(t) = 3000);
  for i := 0 to 2999 do
    Ast.GetString(t, i, s);
    assert(Strings.Length(s) = 1 + i mod 40);
    assert(Ast.StringLength(t, i) = 1 + i mod 40);
    assert(s[0] = "s")
  end;

  (* граница числа узлов *)
  t := Ast.New();
  (*@ invariant -: в дереве узлы 0..Count(t)
      variant: Ast.MaxNodes - Ast.Count(t)
  *)
  while ~Ast.Full(t) do n := Ast.Add(t, Ast.NNil, 1, 1) end;
  assert(Ast.Count(t) = Ast.MaxNodes);
  assert(n = Ast.MaxNodes - 1);
  assert(Ast.Kind(t, n) = Ast.NNil);

  (* граница объёма строк: каждая занимает 1001 байт с 0X *)
  t := Ast.New();
  for i := 0 to len(big) - 2 do big[i] := "z" end;
  big[len(big) - 1] := 0X;
  k := 0;
  (*@ invariant -: в пуле k строк big
      variant: Ast.MaxStringBytes div len(big) - k
  *)
  while Ast.CanAddString(t, big) do
    assert(Ast.AddString(t, big) = k);
    inc(k)
  end;
  assert(k * 1001 <= Ast.MaxStringBytes);
  assert((k + 1) * 1001 > Ast.MaxStringBytes);
  assert(Ast.StringCount(t) = k);
  Ast.GetString(t, k - 1, s);
  assert(Strings.Length(s) = 1000);
  assert(Ast.CanAddString(t, "a") = (k * 1001 + 2 <= Ast.MaxStringBytes));

  Out.String("AstTest: OK"); Out.Ln
end AstTest.
