(*@ module: IntStack
    kind: adt
    purpose: Стек целых чисел ограниченной ёмкости Capacity.
    invariant 100: Valid
*)
MODULE IntStack;

CONST
  Capacity* = 64;

TYPE
  Stack* = POINTER TO StackDesc;
  StackDesc = RECORD
    n: INTEGER;                       (* число занятых ячеек *)
    a: ARRAY Capacity OF INTEGER      (* a[0..n) -- содержимое, вершина a[n-1] *)
  END;

(*@ purpose: Инвариант типа: счётчик в пределах ёмкости.
    modifies: -
*)
PROCEDURE Valid(s: Stack): BOOLEAN;
BEGIN
  RETURN (s # NIL) & (s.n >= 0) & (s.n <= Capacity)
END Valid;

(*@ purpose: Число элементов в стеке.
    pre 20: s # NIL
    post 60: (result >= 0) & (result <= Capacity)
    modifies: -
    example: Size(New()) = 0
*)
PROCEDURE Size*(s: Stack): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  result := s.n;
  ASSERT((result >= 0) & (result <= Capacity), 60);
  RETURN result
END Size;

(*@ purpose: Стек заполнен, Push недопустим.
    pre 20: s # NIL
    post 60: result = (Size(s) = Capacity)
    modifies: -
    example: IsFull(New()) = FALSE
*)
PROCEDURE IsFull*(s: Stack): BOOLEAN;
  VAR result: BOOLEAN;
BEGIN
  ASSERT(s # NIL, 20);
  result := s.n = Capacity;
  ASSERT(result = (Size(s) = Capacity), 60);
  RETURN result
END IsFull;

(*@ purpose: Значение на вершине стека без его снятия.
    pre 20: s # NIL
    pre 21: Size(s) > 0
    modifies: -
    example: после Push(s, 7): Top(s) = 7
*)
PROCEDURE Top*(s: Stack): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(Size(s) > 0, 21);
  result := s.a[s.n - 1];
  RETURN result
END Top;

(*@ purpose: Создать пустой стек.
    post 60: result # NIL
    post 61: Size(result) = 0
    modifies: -
    example: Size(New()) = 0
*)
PROCEDURE New*(): Stack;
  VAR result: Stack;
BEGIN
  NEW(result);
  result.n := 0;
  ASSERT(result # NIL, 60);
  ASSERT(Size(result) = 0, 61);
  ASSERT(Valid(result), 100);
  RETURN result
END New;

(*@ purpose: Положить x на вершину стека.
    pre 20: s # NIL
    pre 21: ~IsFull(s)
    old oldSize: Size(s)
    post 60: Size(s) = oldSize + 1
    post 61: Top(s) = x
    post -: элементы под вершиной не изменились
    modifies: s^
    example: Push(s, 7) на пустом s: Size(s) = 1, Top(s) = 7
*)
PROCEDURE Push*(s: Stack; x: INTEGER);
  VAR oldSize: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(~IsFull(s), 21);
  oldSize := Size(s);
  s.a[s.n] := x;
  INC(s.n);
  ASSERT(Size(s) = oldSize + 1, 60);
  ASSERT(Top(s) = x, 61);
  ASSERT(Valid(s), 100)
END Push;

(*@ purpose: Снять значение с вершины стека в x.
    pre 20: s # NIL
    pre 21: Size(s) > 0
    old oldSize: Size(s)
    old oldTop: Top(s)
    post 60: Size(s) = oldSize - 1
    post 61: x = oldTop
    modifies: s^, x
    example: Push(s, 7); Pop(s, x): x = 7, Size(s) = 0
*)
PROCEDURE Pop*(s: Stack; VAR x: INTEGER);
  VAR oldSize, oldTop: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(Size(s) > 0, 21);
  oldSize := Size(s);
  oldTop := Top(s);
  DEC(s.n);
  x := s.a[s.n];
  ASSERT(Size(s) = oldSize - 1, 60);
  ASSERT(x = oldTop, 61);
  ASSERT(Valid(s), 100)
END Pop;

END IntStack.
