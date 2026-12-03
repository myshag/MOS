(*@ module: LinearCycle
    kind: test
    purpose: Объект не может владеть собой: источник пуст до вычисления места.
*)
module LinearCycle;

type
  Line = linear pointer to LineDesc;
  LineDesc = record next: Line end;

(*@ purpose: Попытка p.next := p.
    modifies: -
*)
procedure P;
  var p: Line;
begin
  new(p);
  p.next := p
end P;

begin
  P
end LinearCycle.
