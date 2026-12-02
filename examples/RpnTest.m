(*@ module: RpnTest
    kind: test
    purpose: Тесты контракта Rpn.
*)
module RpnTest;

import Out, Rpn;

var
  i: integer;
  deep: array 256 of char;

(*@ purpose: Проверить, что Eval(expr) даёт ожидаемые значение и код ошибки.
    modifies: -
*)
procedure Check(expr: array of char; expValue, expErr: integer);
  var value, err: integer;
begin
  Rpn.Eval(expr, value, err);
  assert(err = expErr);
  assert(value = expValue)
end Check;

begin
  Check("3 4 +", 7, Rpn.ok);
  Check("2 3 4 * +", 14, Rpn.ok);
  Check("  42  ", 42, Rpn.ok);
  Check("7 2 /", 3, Rpn.ok);
  Check("0 7 - 2 /", -4, Rpn.ok);
  Check("2147483647", max(integer), Rpn.ok);
  Check("1 +", 0, Rpn.errUnderflow);
  Check("1 0 /", 0, Rpn.errDivZero);
  Check("", 0, Rpn.errSyntax);
  Check("1 2", 0, Rpn.errSyntax);
  Check("1 x", 0, Rpn.errSyntax);
  Check("2147483648", 0, Rpn.errRange);
  Check("99999999999999999999999999", 0, Rpn.errRange);
  Check("2147483647 1 +", 0, Rpn.errRange);
  Check("65536 65536 *", 0, Rpn.errRange);
  (* граница: Capacity + 1 операндов переполняют стек *)
  for i := 0 to 64 do deep[2 * i] := "1"; deep[2 * i + 1] := " " end;
  deep[130] := 0X;
  Check(deep, 0, Rpn.errOverflow);
  Out.String("RpnTest: OK"); Out.Ln
end RpnTest.
