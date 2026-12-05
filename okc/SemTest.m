(*@ module: SemTest
    kind: test
    purpose: Тесты контракта Sem.
*)
module SemTest;

import Out, Sem;

var s: Sem.Info;

begin
  s := Sem.New(10);
  assert(Sem.Size(s) = 10);
  assert((Sem.TypeOf(s, 5) = 0) & (Sem.ObjOf(s, 5) = 0) & ~Sem.IsConst(s, 5));
  Sem.Set(s, 5, 3, 7);
  assert((Sem.TypeOf(s, 5) = 3) & (Sem.ObjOf(s, 5) = 7));
  assert(Sem.TypeOf(s, 4) = 0);
  Sem.SetConst(s, 9, -123456789012);
  assert(Sem.IsConst(s, 9) & (Sem.Value(s, 9) = -123456789012));
  assert(~Sem.IsConst(s, 8));
  Sem.Set(s, 0, 1, 1);
  assert(Sem.TypeOf(s, 0) = 1);
  Sem.SetType(s, 5, 4);
  assert((Sem.TypeOf(s, 5) = 4) & (Sem.ObjOf(s, 5) = 0));
  assert(~Sem.Done(s, 3));
  Sem.MarkDone(s, 3);
  assert(Sem.Done(s, 3) & ~Sem.Done(s, 2));
  Out.String("SemTest: OK"); Out.Ln
end SemTest.
