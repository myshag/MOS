(*@ module: EchoClient
    kind: test
    purpose: Клиент службы /svc/echo из другого процесса; соединение с неизвестным именем и
      с именем, служба которого уже кончилась (PROCESSES.md, шаг 3).
*)
module EchoClient;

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
  Other = contract
    client Rep;
    rest Open: Rep -> Open
  end;

var
  echo: client of Proto;
  other: client of Other;

(*@ purpose: Спросить у c ответ на x.
    modifies: io
*)
procedure Ask(var c: client of Proto; x: integer): integer;
  var result: integer; req: Req; rep: Rep;
begin
  new(req); req.x := x; send(c, req);
  if receive(c, rep) then result := rep.y else result := -1 end;
  dispose(rep);
  return result
end Ask;

(*@ purpose: Клиент номер k: три запроса.
    modifies: io
*)
procedure Client(k: integer);
  var c: client of Proto; i: integer;
begin
  if connect(c, "/svc/echo") then
    for i := 1 to 3 do Out.Int(Ask(c, k * 100 + i), 6) end;
    Out.Ln
  else Out.String("no echo"); Out.Ln
  end;
  dispose(c)
end Client;

begin
  if connect(echo, "/svc/none") then Out.String("none?") else Out.String("none: no") end;
  Out.Ln; dispose(echo);
  if connect(other, "/svc/echo") then Out.String("other?") else Out.String("other: no") end;
  Out.Ln; dispose(other);
  Client(1); Client(2)
end EchoClient.
