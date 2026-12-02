(*@ module: IdGenTest
    kind: test
    purpose: Тесты контракта IdGen.
*)
MODULE IdGenTest;

IMPORT IdGen, Out;

VAR
  a, b: INTEGER;

BEGIN
  ASSERT(IdGen.Issued() = 0);
  IdGen.Next(a);
  ASSERT(a = 1);
  IdGen.Next(b);
  ASSERT(b = 2);
  ASSERT(IdGen.Issued() = 2);
  Out.String("IdGenTest: OK"); Out.Ln
END IdGenTest.
