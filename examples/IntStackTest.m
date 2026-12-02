(*@ module: IntStackTest
    kind: test
    purpose: Тесты контракта IntStack.
*)
MODULE IntStackTest;

IMPORT IntStack, Out;

VAR
  s: IntStack.Stack;
  i, x: INTEGER;

BEGIN
  s := IntStack.New();
  ASSERT(IntStack.Size(s) = 0);
  ASSERT(~IntStack.IsFull(s));
  IntStack.Push(s, 7);
  ASSERT(IntStack.Size(s) = 1);
  ASSERT(IntStack.Top(s) = 7);
  IntStack.Pop(s, x);
  ASSERT(x = 7);
  ASSERT(IntStack.Size(s) = 0);
  (* граница: заполнение до Capacity и обратный порядок извлечения *)
  FOR i := 1 TO IntStack.Capacity DO IntStack.Push(s, i) END;
  ASSERT(IntStack.IsFull(s));
  ASSERT(IntStack.Size(s) = IntStack.Capacity);
  FOR i := IntStack.Capacity TO 1 BY -1 DO
    IntStack.Pop(s, x);
    ASSERT(x = i)
  END;
  ASSERT(IntStack.Size(s) = 0);
  Out.String("IntStackTest: OK"); Out.Ln
END IntStackTest.
