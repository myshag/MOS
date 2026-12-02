(*@ module: DiagTest
    kind: test
    purpose: Тесты контракта Diag.
*)
MODULE DiagTest;

IMPORT Diag, Out, Strings;

VAR
  d: Diag.List;
  i: INTEGER;
  s: ARRAY Diag.MaxText OF CHAR;
  long: ARRAY 2 * Diag.MaxText OF CHAR;

BEGIN
  (* пустой список *)
  d := Diag.New();
  ASSERT(Diag.Count(d) = 0);
  ASSERT(Diag.Total(d) = 0);
  ASSERT(Diag.Errors(d) = 0);

  (* ошибка: все поля записи *)
  Diag.Add(d, Diag.Error, 3, 5, "x");
  ASSERT(Diag.Count(d) = 1);
  ASSERT(Diag.Total(d) = 1);
  ASSERT(Diag.Errors(d) = 1);
  ASSERT(Diag.Severity(d, 0) = Diag.Error);
  ASSERT(Diag.Line(d, 0) = 3);
  ASSERT(Diag.Col(d, 0) = 5);
  Diag.GetText(d, 0, s);
  ASSERT(s = "x");

  (* предупреждение не увеличивает Errors *)
  Diag.Add(d, Diag.Warning, 1, 1, "w");
  ASSERT(Diag.Count(d) = 2);
  ASSERT(Diag.Errors(d) = 1);
  ASSERT(Diag.Severity(d, 1) = Diag.Warning);

  (* пустой текст *)
  Diag.Add(d, Diag.Error, 1, 1, "");
  Diag.GetText(d, 2, s);
  ASSERT(s = "");

  (* длинный текст усекается до MaxText - 1 знаков *)
  FOR i := 0 TO LEN(long) - 2 DO long[i] := "a" END;
  long[LEN(long) - 1] := 0X;
  Diag.Add(d, Diag.Error, 1, 1, long);
  Diag.GetText(d, 3, s);
  ASSERT(Strings.Length(s) = Diag.MaxText - 1);
  ASSERT(s[0] = "a");
  ASSERT(s[Diag.MaxText - 2] = "a");

  (* текст обрывается на первом 0X *)
  COPY("abc", long);
  long[1] := 0X;
  Diag.Add(d, Diag.Error, 1, 1, long);
  Diag.GetText(d, 4, s);
  ASSERT(s = "a");

  (* переполнение: записи сверх MaxCount только учитываются *)
  d := Diag.New();
  FOR i := 1 TO Diag.MaxCount + 5 DO Diag.Add(d, Diag.Error, i, 1, "e") END;
  ASSERT(Diag.Count(d) = Diag.MaxCount);
  ASSERT(Diag.Total(d) = Diag.MaxCount + 5);
  ASSERT(Diag.Errors(d) = Diag.MaxCount + 5);
  ASSERT(Diag.Line(d, 0) = 1);
  ASSERT(Diag.Line(d, Diag.MaxCount - 1) = Diag.MaxCount);
  Diag.Add(d, Diag.Warning, 1, 1, "w");
  ASSERT(Diag.Total(d) = Diag.MaxCount + 6);
  ASSERT(Diag.Errors(d) = Diag.MaxCount + 5);

  Out.String("DiagTest: OK"); Out.Ln
END DiagTest.
