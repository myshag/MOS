(*@ module: PingTask
    kind: test
    purpose: Замер: n обменов запрос-ответ между двумя задачами одного процесса.
*)
module PingTask;

import Out;

const
  N = 1000000;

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
  cl: client of Proto;
  sv: server of Proto;
  q: Req;
  a: Rep;
  i, sum: integer;

(*@ purpose: Отвечать x + 1, пока клиент не закроет канал.
    modifies: io
*)
procedure Server(s: server of Proto);
  var req: Req; rep: Rep;
begin
  (*@ invariant -: req и rep пусты
      variant: число запросов, которые клиент ещё пошлёт
  *)
  while receive(s, req) do
    new(rep); rep.y := req.x + 1; dispose(req); send(s, rep)
  end;
  dispose(req); dispose(s)
end Server;

begin
  channel(cl, sv); spawn Server(sv);
  sum := 0;
  for i := 1 to N do
    new(q); q.x := i; send(cl, q);
    if receive(cl, a) then sum := (sum + a.y) mod 1000000 end;
    dispose(a)
  end;
  dispose(cl);
  Out.Int(sum, 0); Out.Ln
end PingTask.
