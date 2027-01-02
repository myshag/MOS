(*@ module: PingClient
    kind: test
    purpose: Замер: n обменов запрос-ответ со службой /svc/ping в другом процессе.
*)
module PingClient;

import Out;

const
  N = 100000;

type
  Req = linear pointer to ReqDesc;
  ReqDesc = record x: integer end;
  Rep = linear pointer to RepDesc;
  RepDesc = record y: integer end;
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
  i, sum: integer;

begin
  sum := 0;
  if connect(c, "/svc/ping") then
    for i := 1 to N do
      new(req); req.x := i; send(c, req);
      if receive(c, rep) then sum := (sum + rep.y) mod 1000000 end;
      dispose(rep)
    end
  end;
  dispose(c);
  Out.Int(sum, 0); Out.Ln
end PingClient.
