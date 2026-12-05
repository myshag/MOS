(*@ module: CycleB
    kind: test
    purpose: Взаимная блокировка двух процессов (K-19): каждый принимает запрос своей службы
      и не отвечает, а сам ждёт ответа от службы другого.
*)
module CycleB;

import Out;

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
  r: Req;
  a: Rep;

(*@ purpose: Принять запрос клиента службы и ждать следующего, не отвечая.
    modifies: io
*)
procedure Serve;
  var s: server of Proto; q: Req;
begin
  if accept(s, "/cycle/b") then
    (*@ invariant -: q пуст
        variant: число запросов, которые клиент ещё пошлёт
    *)
    while receive(s, q) do dispose(q) end
  end;
  dispose(q); dispose(s)
end Serve;

begin
  spawn Serve();
  if connect(c, "/cycle/a") then
    new(r); send(c, r);
    if receive(c, a) then Out.String("B: got") else Out.String("B: closed") end;
    Out.Ln
  end;
  dispose(r); dispose(a); dispose(c)
end CycleB.
