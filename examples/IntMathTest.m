(*@ module: IntMathTest
    kind: test
    purpose: Тесты контракта IntMath.
*)
module IntMathTest;

import IntMath, Out;

begin
  assert(IntMath.FitsInt(0));
  assert(IntMath.FitsInt(max(integer)));
  assert(IntMath.FitsInt(min(integer)));
  assert(~IntMath.FitsInt(long(max(integer)) + 1));
  assert(~IntMath.FitsInt(long(min(integer)) - 1));
  assert(IntMath.Gcd(12, 18) = 6);
  assert(IntMath.Gcd(0, 5) = 5);
  assert(IntMath.Gcd(5, 0) = 5);
  assert(IntMath.Gcd(17, 13) = 1);
  assert(IntMath.Gcd(max(integer), max(integer)) = max(integer));
  Out.String("IntMathTest: OK"); Out.Ln
end IntMathTest.
