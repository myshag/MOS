(*@ module: ChanProto
    kind: test
    purpose: send сообщения, которого не допускает состояние канала, -- ловушка (K-15).
*)
module ChanProto;

type
  Req = linear pointer to ReqDesc;
  ReqDesc = record end;
  Rep = linear pointer to RepDesc;
  RepDesc = record end;
  Proto = contract
    client Req;
    server Rep;
    rest Ready: Req -> Busy;
    Busy: Rep -> Ready
  end;

var
  s: server of Proto;
  c: client of Proto;
  r: Req;

begin
  channel(c, s);
  new(r); send(c, r);
  new(r); send(c, r)
end ChanProto.
