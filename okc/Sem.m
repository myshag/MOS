(*@ module: Sem
    kind: adt
    purpose: Результаты семантического анализа по узлам дерева: тип, объект и значение константы.
    invariant 100: Valid
    note: Вектор заводится под число узлов дерева. Узел без записи имеет тип 0 (NoType), объект 0
      (NoObj) и не является константой. Тип -- номер из Types, объект -- номер из Symbols.
      Значение константы хранится числом longint: целые -- сами, знак -- код, boolean -- 0 или 1,
      set -- битовая маска; вещественные и строковые значения здесь не хранятся. Отметка Done
      говорит, что узел уже проверен (в том числе с ошибкой), и позволяет не проверять повторно
      узел, общий для нескольких имён.
*)
module Sem;

type
  Info* = pointer to InfoDesc;
  Ints = pointer to array of integer;
  Longs = pointer to array of longint;
  Flags = pointer to array of boolean;
  InfoDesc = record
    n: integer;              (* число узлов дерева *)
    types, objs: Ints;
    vals: Longs;
    isConst, done: Flags
  end;

(*@ purpose: Инвариант типа: векторы на месте и одной длины n.
    modifies: -
*)
procedure Valid(s: Info): boolean;
begin
  return (s # nil) & (s.types # nil) & (s.objs # nil) & (s.vals # nil) & (s.isConst # nil)
    & (s.n >= 1) & (len(s.types^) = s.n) & (len(s.objs^) = s.n) & (len(s.vals^) = s.n)
    & (len(s.isConst^) = s.n) & (s.done # nil) & (len(s.done^) = s.n)
end Valid;

(*@ purpose: Пустые результаты для дерева из n узлов (n -- Ast.Count).
    pre 20: n >= 1
    post 60: result # nil
    modifies: -
    example: New(10) хранит данные для узлов 0..9
*)
procedure New*(n: integer): Info;
  var result: Info; k: integer;
begin
  assert(n >= 1, 20);
  new(result);
  new(result.types, n); new(result.objs, n); new(result.vals, n); new(result.isConst, n);
  new(result.done, n);
  result.n := n;
  for k := 0 to n - 1 do
    result.types[k] := 0; result.objs[k] := 0; result.vals[k] := 0; result.isConst[k] := false;
    result.done[k] := false
  end;
  assert(result # nil, 60);
  assert(Valid(result), 100);
  return result
end New;

(*@ purpose: Число узлов, для которых есть место.
    pre 20: s # nil
    post 60: result >= 1
    modifies: -
    example: Size(New(10)) = 10
*)
procedure Size*(s: Info): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  result := s.n;
  assert(result >= 1, 60);
  return result
end Size;

(*@ purpose: Тип выражения n или 0.
    pre 20: s # nil
    pre 21: (n >= 0) & (n < Size(s))
    post 60: result >= 0
    modifies: -
    example: для нового Info результат 0
*)
procedure TypeOf*(s: Info; n: integer): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  assert((n >= 0) & (n < Size(s)), 21);
  result := s.types[n];
  assert(result >= 0, 60);
  return result
end TypeOf;

(*@ purpose: Объект, на который указывает обозначение n, или 0.
    pre 20: s # nil
    pre 21: (n >= 0) & (n < Size(s))
    post 60: result >= 0
    modifies: -
    example: для нового Info результат 0
*)
procedure ObjOf*(s: Info; n: integer): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  assert((n >= 0) & (n < Size(s)), 21);
  result := s.objs[n];
  assert(result >= 0, 60);
  return result
end ObjOf;

(*@ purpose: Выражение n -- константа.
    pre 20: s # nil
    pre 21: (n >= 0) & (n < Size(s))
    modifies: -
    example: для нового Info результат false
*)
procedure IsConst*(s: Info; n: integer): boolean;
  var result: boolean;
begin
  assert(s # nil, 20);
  assert((n >= 0) & (n < Size(s)), 21);
  result := s.isConst[n];
  return result
end IsConst;

(*@ purpose: Значение константы n.
    pre 20: s # nil
    pre 21: (n >= 0) & (n < Size(s))
    pre 22: IsConst(s, n)
    modifies: -
    example: после SetConst(s, n, 5): Value(s, n) = 5
*)
procedure Value*(s: Info; n: integer): longint;
  var result: longint;
begin
  assert(s # nil, 20);
  assert((n >= 0) & (n < Size(s)), 21);
  assert(IsConst(s, n), 22);
  result := s.vals[n];
  return result
end Value;

(*@ purpose: Записать тип ty (и, если нужно, объект obj) для узла n.
    pre 20: s # nil
    pre 21: (n >= 0) & (n < Size(s))
    pre 22: (ty >= 0) & (obj >= 0)
    post 60: (TypeOf(s, n) = ty) & (ObjOf(s, n) = obj)
    modifies: s^
    example: Set(s, n, 3, 0) -- у узла n тип 3
*)
procedure Set*(s: Info; n, ty, obj: integer);
begin
  assert(s # nil, 20);
  assert((n >= 0) & (n < Size(s)), 21);
  assert((ty >= 0) & (obj >= 0), 22);
  s.types[n] := ty; s.objs[n] := obj;
  assert((TypeOf(s, n) = ty) & (ObjOf(s, n) = obj), 60);
  assert(Valid(s), 100)
end Set;

(*@ purpose: Записать тип ty для узла n без объекта.
    pre 20: s # nil
    pre 21: (n >= 0) & (n < Size(s))
    pre 22: ty >= 0
    post 60: (TypeOf(s, n) = ty) & (ObjOf(s, n) = 0)
    modifies: s^
    example: SetType(s, n, 3) -- у узла n тип 3, объекта нет
*)
procedure SetType*(s: Info; n, ty: integer);
begin
  assert(s # nil, 20);
  assert((n >= 0) & (n < Size(s)), 21);
  assert(ty >= 0, 22);
  Set(s, n, ty, 0);
  assert((TypeOf(s, n) = ty) & (ObjOf(s, n) = 0), 60)
end SetType;

(*@ purpose: Узел n отмечен как проверенный.
    pre 20: s # nil
    pre 21: (n >= 0) & (n < Size(s))
    modifies: -
    example: для нового Info результат false
*)
procedure Done*(s: Info; n: integer): boolean;
  var result: boolean;
begin
  assert(s # nil, 20);
  assert((n >= 0) & (n < Size(s)), 21);
  result := s.done[n];
  return result
end Done;

(*@ purpose: Отметить узел n как проверенный.
    pre 20: s # nil
    pre 21: (n >= 0) & (n < Size(s))
    post 60: Done(s, n)
    modifies: s^
    example: после MarkDone(s, n): Done(s, n)
*)
procedure MarkDone*(s: Info; n: integer);
begin
  assert(s # nil, 20);
  assert((n >= 0) & (n < Size(s)), 21);
  s.done[n] := true;
  assert(Done(s, n), 60);
  assert(Valid(s), 100)
end MarkDone;

(*@ purpose: Отметить узел n константой со значением v.
    pre 20: s # nil
    pre 21: (n >= 0) & (n < Size(s))
    post 60: IsConst(s, n) & (Value(s, n) = v)
    modifies: s^
    example: SetConst(s, n, 5): Value(s, n) = 5
*)
procedure SetConst*(s: Info; n: integer; v: longint);
begin
  assert(s # nil, 20);
  assert((n >= 0) & (n < Size(s)), 21);
  s.isConst[n] := true; s.vals[n] := v;
  assert(IsConst(s, n) & (Value(s, n) = v), 60);
  assert(Valid(s), 100)
end SetConst;

end Sem.
