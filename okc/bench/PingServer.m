(*@ module: PingServer
    kind: test
    purpose: Замер: служба /svc/ping отвечает x + 1 на каждый запрос.
*)
module PingServer;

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
  s: server of Proto;
  req: Req;
  rep: Rep;

begin
  if accept(s, "/svc/ping") then
    (*@ invariant -: req и rep пусты
        variant: число запросов, которые клиент ещё пошлёт
    *)
    while receive(s, req) do
      new(rep); rep.y := req.x + 1; dispose(req); send(s, rep)
    end
  end;
  dispose(req); dispose(s)
end PingServer.
