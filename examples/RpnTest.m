(*@ module: RpnTest
    kind: test
    purpose: Тесты контракта Rpn.
*)
MODULE RpnTest;

IMPORT Out, Rpn;

VAR
  i: INTEGER;
  deep: ARRAY 256 OF CHAR;

(*@ purpose: Проверить, что Eval(expr) даёт ожидаемые значение и код ошибки.
    modifies: -
*)
PROCEDURE Check(expr: ARRAY OF CHAR; expValue, expErr: INTEGER);
  VAR value, err: INTEGER;
BEGIN
  Rpn.Eval(expr, value, err);
  ASSERT(err = expErr);
  ASSERT(value = expValue)
END Check;

BEGIN
  Check("3 4 +", 7, Rpn.ok);
  Check("2 3 4 * +", 14, Rpn.ok);
  Check("  42  ", 42, Rpn.ok);
  Check("7 2 /", 3, Rpn.ok);
  Check("0 7 - 2 /", -4, Rpn.ok);
  Check("2147483647", MAX(INTEGER), Rpn.ok);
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
  FOR i := 0 TO 64 DO deep[2 * i] := "1"; deep[2 * i + 1] := " " END;
  deep[130] := 0X;
  Check(deep, 0, Rpn.errOverflow);
  Out.String("RpnTest: OK"); Out.Ln
END RpnTest.
