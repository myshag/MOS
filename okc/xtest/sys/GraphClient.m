(*@ module: GraphClient
    kind: test
    purpose: Клиент службы /svc/graph: посылает граф блоков и печатает ответ (N-4).
*)
module GraphClient;

import Out;

type
  Line = linear pointer to LineDesc;
  LineDesc = record len: integer; next: Line end;
  Bytes = linear pointer to array of char;
  Req = linear pointer to BoxDesc;
  Rep = linear pointer to BoxDesc;
  BoxDesc = record a: array 3 of Line; b: Bytes; n: integer end;
  Proto = contract
    client Req;
    server Rep;
    rest Ready: Req -> Busy;
    Busy: Rep -> Ready
  end;

var
  c: client of Proto;
  req: Req;
  rep: Rep;
  cur: Line;
  k: integer;

(*@ purpose: Список 1 .. n.
    modifies: -
*)
procedure Lines(n: integer): Line;
  var result, node: Line; i: integer;
begin
  result := nil;
  for i := n to 1 by -1 do
    new(node); node.len := i; node.next := result; result := node
  end;
  return result
end Lines;

begin
  if connect(c, "/svc/graph") then
    new(req); req.a[0] := Lines(5); req.a[2] := Lines(100); req.n := 0;
    new(req.b, 6); req.b[0] := "n"; req.b[1] := "e"; req.b[2] := "t"; req.b[3] := 0X;
    send(c, req);
    if receive(c, rep) then
      Out.String("n "); Out.Int(rep.n, 0); Out.String(" a0");
      cur := rep.a[0];
      (*@ invariant -: напечатано начало перевёрнутого списка до cur
          variant: длина списка от cur
      *)
      while cur # nil do
        Out.Int(cur.len, 2); rep.a[0] := cur.next; dispose(cur); cur := rep.a[0]
      end;
      Out.String(" a1 "); if rep.a[1] = nil then Out.String("nil") end;
      Out.String(" b "); k := 0;
      (*@ invariant -: напечатаны rep.b[0 .. k - 1]
          variant: len(rep.b^) - k
      *)
      while (k < len(rep.b^)) & (rep.b[k] # 0X) do Out.Char(rep.b[k]); inc(k) end;
      Out.Ln
    end;
    dispose(rep)
  end;
  dispose(c)
end GraphClient.
