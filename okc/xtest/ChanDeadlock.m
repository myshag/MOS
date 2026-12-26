(*@ module: ChanDeadlock
    kind: test
    purpose: Все задачи ждут -- ловушка deadlock в месте ожидания (K-4).
*)
module ChanDeadlock;

type
  Req = linear pointer to ReqDesc;
  ReqDesc = record end;
  Proto = contract
    client Req;
    rest Ready: Req -> Ready
  end;

var
  s: server of Proto;
  c: client of Proto;
  r: Req;

begin
  channel(c, s);
  if receive(s, r) then dispose(r) end
end ChanDeadlock.
