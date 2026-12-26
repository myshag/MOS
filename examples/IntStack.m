(*@ module: IntStack
    kind: adt
    purpose: Стек целых чисел ограниченной ёмкости Capacity.
    invariant 100: Valid
*)
module IntStack;

const
  Capacity* = 64;

type
  Stack* = pointer to StackDesc;
  StackDesc = record
    n: integer;                       (* число занятых ячеек *)
    a: array Capacity of integer      (* a[0..n) -- содержимое, вершина a[n-1] *)
  end;

(*@ purpose: Инвариант типа: счётчик в пределах ёмкости.
    modifies: -
*)
procedure Valid(s: Stack): boolean;
begin
  return (s # nil) & (s.n >= 0) & (s.n <= Capacity)
end Valid;

(*@ purpose: Число элементов в стеке.
    pre 20: s # nil
    post 60: (result >= 0) & (result <= Capacity)
    modifies: -
    example: Size(New()) = 0
*)
procedure Size*(s: Stack): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  result := s.n;
  assert((result >= 0) & (result <= Capacity), 60);
  return result
end Size;

(*@ purpose: Стек заполнен, Push недопустим.
    pre 20: s # nil
    post 60: result = (Size(s) = Capacity)
    modifies: -
    example: IsFull(New()) = false
*)
procedure IsFull*(s: Stack): boolean;
  var result: boolean;
begin
  assert(s # nil, 20);
  result := s.n = Capacity;
  assert(result = (Size(s) = Capacity), 60);
  return result
end IsFull;

(*@ purpose: Значение на вершине стека без его снятия.
    pre 20: s # nil
    pre 21: Size(s) > 0
    modifies: -
    example: после Push(s, 7): Top(s) = 7
*)
procedure Top*(s: Stack): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  assert(Size(s) > 0, 21);
  result := s.a[s.n - 1];
  return result
end Top;

(*@ purpose: Создать пустой стек.
    post 60: result # nil
    post 61: Size(result) = 0
    modifies: -
    example: Size(New()) = 0
*)
procedure New*(): Stack;
  var result: Stack;
begin
  new(result);
  result.n := 0;
  assert(result # nil, 60);
  assert(Size(result) = 0, 61);
  assert(Valid(result), 100);
  return result
end New;

(*@ purpose: Положить x на вершину стека.
    pre 20: s # nil
    pre 21: ~IsFull(s)
    old oldSize: Size(s)
    post 60: Size(s) = oldSize + 1
    post 61: Top(s) = x
    post -: элементы под вершиной не изменились
    modifies: s^
    example: Push(s, 7) на пустом s: Size(s) = 1, Top(s) = 7
*)
procedure Push*(s: Stack; x: integer);
  var oldSize: integer;
begin
  assert(s # nil, 20);
  assert(~IsFull(s), 21);
  oldSize := Size(s);
  s.a[s.n] := x;
  inc(s.n);
  assert(Size(s) = oldSize + 1, 60);
  assert(Top(s) = x, 61);
  assert(Valid(s), 100)
end Push;

(*@ purpose: Снять значение с вершины стека в x.
    pre 20: s # nil
    pre 21: Size(s) > 0
    old oldSize: Size(s)
    old oldTop: Top(s)
    post 60: Size(s) = oldSize - 1
    post 61: x = oldTop
    modifies: s^, x
    example: Push(s, 7); Pop(s, x): x = 7, Size(s) = 0
*)
procedure Pop*(s: Stack; var x: integer);
  var oldSize, oldTop: integer;
begin
  assert(s # nil, 20);
  assert(Size(s) > 0, 21);
  oldSize := Size(s);
  oldTop := Top(s);
  dec(s.n);
  x := s.a[s.n];
  assert(Size(s) = oldSize - 1, 60);
  assert(x = oldTop, 61);
  assert(Valid(s), 100)
end Pop;

end IntStack.
