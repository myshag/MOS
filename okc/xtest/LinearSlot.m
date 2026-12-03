(*@ module: LinearSlot
    kind: test
    purpose: new в непустое проверяемое место -- ловушка (X-9).
*)
module LinearSlot;

type
  Line = linear pointer to LineDesc;
  LineDesc = record len: integer end;

var
  g: Line;

begin
  new(g);
  new(g)
end LinearSlot.
