(*@ module: IdGenTest
    kind: test
    purpose: Тесты контракта IdGen.
*)
module IdGenTest;

import IdGen, Out;

var
  a, b: integer;

begin
  assert(IdGen.Issued() = 0);
  IdGen.Next(a);
  assert(a = 1);
  IdGen.Next(b);
  assert(b = 2);
  assert(IdGen.Issued() = 2);
  Out.String("IdGenTest: OK"); Out.Ln
end IdGenTest.
