(*@ module: ChanUnexpected
    kind: test
    purpose: receive, когда первым в очереди стоит сообщение другого типа, -- ловушка (K-15).
*)
module ChanUnexpected;

import Out;

type
  Req = linear pointer to ReqDesc;
  ReqDesc = record end;
  Rep = linear pointer to RepDesc;
  RepDesc = record end;
  Err = linear pointer to ErrDesc;
  ErrDesc = record end;
  Proto = contract
    client Req;
    server Rep, Err;
    rest Ready: Req -> Busy;
    Busy: Rep -> Ready, Err -> Ready
  end;

var
  s: server of Proto;
  c: client of Proto;
  q: Req;
  p: Rep;
  e: Err;

begin
  channel(c, s);
  new(q); send(c, q);
  if receive(s, q) then Out.String("request"); Out.Ln end;
  new(e); send(s, e);
  if receive(c, p) then Out.String("reply") end
end ChanUnexpected.
