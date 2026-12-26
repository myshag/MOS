(*@ module: LinearLost
    kind: test
    purpose: Локальный массив с непустым линейным элементом при выходе -- ловушка.
*)
module LinearLost;

type
  Line = linear pointer to LineDesc;
  LineDesc = record len: integer end;

(*@ purpose: Потерять объект в локальном массиве.
    modifies: -
*)
procedure P;
  var a: array 2 of Line;
begin
  new(a[1])
end P;

begin
  P
end LinearLost.
