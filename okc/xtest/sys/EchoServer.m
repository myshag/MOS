(*@ module: EchoServer
    kind: test
    purpose: Служба /svc/echo в отдельном процессе: на запрос x отвечает x * 10; принимает
      двух клиентов, каждого -- своей задачей (PROCESSES.md, шаг 3).
*)
module EchoServer;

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
  sv: server of Proto;
  i: integer;

(*@ purpose: Отвечать клиенту s, пока он не закроет канал.
    modifies: io
*)
procedure Serve(s: server of Proto);
  var req: Req; rep: Rep;
begin
  (*@ invariant -: req и rep пусты
      variant: число запросов, которые клиент ещё пошлёт
  *)
  while receive(s, req) do
    new(rep); rep.y := req.x * 10; dispose(req); send(s, rep)
  end;
  dispose(req); dispose(s)
end Serve;

begin
  for i := 1 to 2 do
    if accept(sv, "/svc/echo") then spawn Serve(sv) end;
    dispose(sv)
  end
end EchoServer.
