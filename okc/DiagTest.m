(*@ module: DiagTest
    kind: test
    purpose: Тесты контракта Diag.
*)
module DiagTest;

import Diag, Out, Strings;

var
  d: Diag.List;
  i: integer;
  s: array Diag.MaxText of char;
  tooLong: array 2 * Diag.MaxText of char;

begin
  (* пустой список *)
  d := Diag.New();
  assert(Diag.Count(d) = 0);
  assert(Diag.Total(d) = 0);
  assert(Diag.Errors(d) = 0);

  (* ошибка: все поля записи *)
  Diag.Add(d, Diag.Error, 3, 5, "x");
  assert(Diag.Count(d) = 1);
  assert(Diag.Total(d) = 1);
  assert(Diag.Errors(d) = 1);
  assert(Diag.Severity(d, 0) = Diag.Error);
  assert(Diag.Line(d, 0) = 3);
  assert(Diag.Col(d, 0) = 5);
  Diag.GetText(d, 0, s);
  assert(s = "x");

  (* предупреждение не увеличивает Errors *)
  Diag.Add(d, Diag.Warning, 1, 1, "w");
  assert(Diag.Count(d) = 2);
  assert(Diag.Errors(d) = 1);
  assert(Diag.Severity(d, 1) = Diag.Warning);

  (* пустой текст *)
  Diag.Add(d, Diag.Error, 1, 1, "");
  Diag.GetText(d, 2, s);
  assert(s = "");

  (* длинный текст усекается до MaxText - 1 знаков *)
  for i := 0 to len(tooLong) - 2 do tooLong[i] := "a" end;
  tooLong[len(tooLong) - 1] := 0X;
  Diag.Add(d, Diag.Error, 1, 1, tooLong);
  Diag.GetText(d, 3, s);
  assert(Strings.Length(s) = Diag.MaxText - 1);
  assert(s[0] = "a");
  assert(s[Diag.MaxText - 2] = "a");

  (* текст обрывается на первом 0X *)
  copy("abc", tooLong);
  tooLong[1] := 0X;
  Diag.Add(d, Diag.Error, 1, 1, tooLong);
  Diag.GetText(d, 4, s);
  assert(s = "a");

  (* переполнение: записи сверх MaxCount только учитываются *)
  d := Diag.New();
  for i := 1 to Diag.MaxCount + 5 do Diag.Add(d, Diag.Error, i, 1, "e") end;
  assert(Diag.Count(d) = Diag.MaxCount);
  assert(Diag.Total(d) = Diag.MaxCount + 5);
  assert(Diag.Errors(d) = Diag.MaxCount + 5);
  assert(Diag.Line(d, 0) = 1);
  assert(Diag.Line(d, Diag.MaxCount - 1) = Diag.MaxCount);
  Diag.Add(d, Diag.Warning, 1, 1, "w");
  assert(Diag.Total(d) = Diag.MaxCount + 6);
  assert(Diag.Errors(d) = Diag.MaxCount + 5);

  Out.String("DiagTest: OK"); Out.Ln
end DiagTest.
