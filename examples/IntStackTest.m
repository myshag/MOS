(*@ module: IntStackTest
    kind: test
    purpose: Тесты контракта IntStack.
*)
module IntStackTest;

import IntStack, Out;

var
  s: IntStack.Stack;
  i, x: integer;

begin
  s := IntStack.New();
  assert(IntStack.Size(s) = 0);
  assert(~IntStack.IsFull(s));
  IntStack.Push(s, 7);
  assert(IntStack.Size(s) = 1);
  assert(IntStack.Top(s) = 7);
  IntStack.Pop(s, x);
  assert(x = 7);
  assert(IntStack.Size(s) = 0);
  (* граница: заполнение до Capacity и обратный порядок извлечения *)
  for i := 1 to IntStack.Capacity do IntStack.Push(s, i) end;
  assert(IntStack.IsFull(s));
  assert(IntStack.Size(s) = IntStack.Capacity);
  for i := IntStack.Capacity to 1 by -1 do
    IntStack.Pop(s, x);
    assert(x = i)
  end;
  assert(IntStack.Size(s) = 0);
  Out.String("IntStackTest: OK"); Out.Ln
end IntStackTest.
