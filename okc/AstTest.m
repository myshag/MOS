(*@ module: AstTest
    kind: test
    purpose: Тесты контракта Ast.
*)
MODULE AstTest;

IMPORT Ast, Out, Strings;

VAR
  t: Ast.Tree;
  i, n, m, k, a, b: INTEGER;
  s: ARRAY 2048 OF CHAR;
  big: ARRAY 1001 OF CHAR;

BEGIN
  (* пустое дерево *)
  t := Ast.New();
  ASSERT(Ast.Count(t) = 1);
  ASSERT(~Ast.Full(t));
  ASSERT(Ast.StringCount(t) = 0);
  ASSERT(~Ast.IsNode(t, 0));
  ASSERT(~Ast.IsNode(t, 1));
  ASSERT(~Ast.IsNode(t, -1));

  (* первый узел: номер, поля и значения по умолчанию *)
  n := Ast.Add(t, Ast.NNil, 3, 5);
  ASSERT(n = 1);
  ASSERT(Ast.Count(t) = 2);
  ASSERT(Ast.IsNode(t, 1));
  ASSERT(~Ast.IsNode(t, 2));
  ASSERT(Ast.Kind(t, n) = Ast.NNil);
  ASSERT((Ast.Line(t, n) = 3) & (Ast.Col(t, n) = 5));
  ASSERT(Ast.Val(t, n) = 0);
  ASSERT(Ast.Str(t, n) = Ast.NoStr);
  ASSERT(Ast.Next(t, n) = Ast.NoNode);
  FOR k := 0 TO Ast.Children - 1 DO ASSERT(Ast.Child(t, n, k) = Ast.NoNode) END;

  (* крайние виды *)
  m := Ast.Add(t, Ast.NModule, 1, 1);
  ASSERT(m = 2);
  ASSERT(Ast.Kind(t, m) = Ast.NModule);
  m := Ast.Add(t, Ast.MaxKind, 1, 1);
  ASSERT(Ast.Kind(t, m) = Ast.MaxKind);

  (* число: знак и границы LONGINT *)
  Ast.SetVal(t, n, -7);
  ASSERT(Ast.Val(t, n) = -7);
  Ast.SetVal(t, n, MAX(LONGINT));
  ASSERT(Ast.Val(t, n) = MAX(LONGINT));
  Ast.SetVal(t, n, MIN(LONGINT));
  ASSERT(Ast.Val(t, n) = MIN(LONGINT));

  (* связи: ребёнок раньше родителя, следующий позже *)
  Ast.SetChild(t, 3, 0, 1);
  Ast.SetChild(t, 3, 3, 2);
  ASSERT(Ast.Child(t, 3, 0) = 1);
  ASSERT(Ast.Child(t, 3, 1) = Ast.NoNode);
  ASSERT(Ast.Child(t, 3, 3) = 2);
  Ast.SetChild(t, 3, 0, Ast.NoNode);
  ASSERT(Ast.Child(t, 3, 0) = Ast.NoNode);
  Ast.SetNext(t, 1, 3);
  ASSERT(Ast.Next(t, 1) = 3);
  Ast.SetNext(t, 1, Ast.NoNode);
  ASSERT(Ast.Next(t, 1) = Ast.NoNode);
  Ast.SetNext(t, 2, 3);
  ASSERT(Ast.Next(t, 2) = 3);
  ASSERT(Ast.Next(t, 3) = Ast.NoNode);

  (* строки *)
  ASSERT(Ast.CanAddString(t, "x"));
  a := Ast.AddString(t, "");
  b := Ast.AddString(t, "abc");
  ASSERT((a = 0) & (b = 1));
  ASSERT(Ast.StringCount(t) = 2);
  ASSERT(Ast.StringLength(t, a) = 0);
  ASSERT(Ast.StringLength(t, b) = 3);
  Ast.GetString(t, a, s);
  ASSERT(s = "");
  Ast.GetString(t, b, s);
  ASSERT(s = "abc");
  Ast.SetStr(t, 1, b);
  ASSERT(Ast.Str(t, 1) = b);
  Ast.SetStr(t, 1, Ast.NoStr);
  ASSERT(Ast.Str(t, 1) = Ast.NoStr);
  Ast.SetStr(t, 2, a);
  ASSERT(Ast.Str(t, 2) = a);
  (* добавление не портит прежних строк *)
  FOR i := 0 TO LEN(s) - 2 DO s[i] := CHR(ORD("a") + i MOD 26) END;
  s[LEN(s) - 1] := 0X;
  a := Ast.AddString(t, s);
  ASSERT(Ast.StringLength(t, a) = LEN(s) - 1);
  Ast.GetString(t, b, big);
  ASSERT(big = "abc");
  Ast.GetString(t, a, s);
  ASSERT((s[0] = "a") & (s[26] = "a") & (s[LEN(s) - 2] = CHR(ORD("a") + (LEN(s) - 2) MOD 26)));
  (* строка с символами из старших кодов *)
  a := Ast.AddString(t, "Привет");
  Ast.GetString(t, a, s);
  ASSERT(s = "Привет");

  (* рост пула узлов: данные сохраняются *)
  t := Ast.New();
  FOR i := 1 TO 5000 DO
    n := Ast.Add(t, Ast.NIntLit, i, i + 1);
    ASSERT(n = i);
    Ast.SetVal(t, n, 2 * i);
    IF i > 1 THEN Ast.SetChild(t, n, 1, i - 1); Ast.SetNext(t, n - 1, n) END
  END;
  ASSERT(Ast.Count(t) = 5001);
  FOR i := 1 TO 5000 DO
    ASSERT(Ast.Kind(t, i) = Ast.NIntLit);
    ASSERT((Ast.Line(t, i) = i) & (Ast.Col(t, i) = i + 1));
    ASSERT(Ast.Val(t, i) = 2 * i);
    IF i > 1 THEN
      ASSERT(Ast.Child(t, i, 1) = i - 1);
      ASSERT(Ast.Next(t, i - 1) = i)
    END
  END;
  ASSERT(Ast.Next(t, 5000) = Ast.NoNode);

  (* рост пула строк: тысячи строк разной длины *)
  FOR i := 0 TO 2999 DO
    COPY("s", s);
    FOR k := 1 TO i MOD 40 DO Strings.Append("x", s) END;
    ASSERT(Ast.AddString(t, s) = i)
  END;
  ASSERT(Ast.StringCount(t) = 3000);
  FOR i := 0 TO 2999 DO
    Ast.GetString(t, i, s);
    ASSERT(Strings.Length(s) = 1 + i MOD 40);
    ASSERT(Ast.StringLength(t, i) = 1 + i MOD 40);
    ASSERT(s[0] = "s")
  END;

  (* граница числа узлов *)
  t := Ast.New();
  WHILE ~Ast.Full(t) DO n := Ast.Add(t, Ast.NNil, 1, 1) END;
  ASSERT(Ast.Count(t) = Ast.MaxNodes);
  ASSERT(n = Ast.MaxNodes - 1);
  ASSERT(Ast.Kind(t, n) = Ast.NNil);

  (* граница объёма строк: каждая занимает 1001 байт с 0X *)
  t := Ast.New();
  FOR i := 0 TO LEN(big) - 2 DO big[i] := "z" END;
  big[LEN(big) - 1] := 0X;
  k := 0;
  WHILE Ast.CanAddString(t, big) DO
    ASSERT(Ast.AddString(t, big) = k);
    INC(k)
  END;
  ASSERT(k * 1001 <= Ast.MaxStringBytes);
  ASSERT((k + 1) * 1001 > Ast.MaxStringBytes);
  ASSERT(Ast.StringCount(t) = k);
  Ast.GetString(t, k - 1, s);
  ASSERT(Strings.Length(s) = 1000);
  ASSERT(Ast.CanAddString(t, "a") = (k * 1001 + 2 <= Ast.MaxStringBytes));

  Out.String("AstTest: OK"); Out.Ln
END AstTest.
