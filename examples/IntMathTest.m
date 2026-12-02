(*@ module: IntMathTest
    kind: test
    purpose: Тесты контракта IntMath.
*)
MODULE IntMathTest;

IMPORT IntMath, Out;

BEGIN
  ASSERT(IntMath.FitsInt(0));
  ASSERT(IntMath.FitsInt(MAX(INTEGER)));
  ASSERT(IntMath.FitsInt(MIN(INTEGER)));
  ASSERT(~IntMath.FitsInt(LONG(MAX(INTEGER)) + 1));
  ASSERT(~IntMath.FitsInt(LONG(MIN(INTEGER)) - 1));
  ASSERT(IntMath.Gcd(12, 18) = 6);
  ASSERT(IntMath.Gcd(0, 5) = 5);
  ASSERT(IntMath.Gcd(5, 0) = 5);
  ASSERT(IntMath.Gcd(17, 13) = 1);
  ASSERT(IntMath.Gcd(MAX(INTEGER), MAX(INTEGER)) = MAX(INTEGER));
  Out.String("IntMathTest: OK"); Out.Ln
END IntMathTest.
