(*@ module: CrashClient
    kind: test
    purpose: Клиент службы /svc/crash: посылает ей конец канала в сообщении и получает по
      нему числа, затем видит закрытый канал, когда служба падает (PROCESSES.md, шаг 3).
*)
module CrashClient;

import Out;

type
  Req = linear pointer to ReqDesc;
  ReqDesc = record x: integer end;
  Rep = linear pointer to RepDesc;
  RepDesc = record y: integer end;
  Num = linear pointer to NumDesc;
  NumDesc = record v: integer end;
  Stream = contract
    client Num;
    rest Open: Num -> Open
  end;
  Box = linear pointer to BoxDesc;
  BoxDesc = record out: client of Stream; count: integer end;
  Proto = contract
    client Req, Box;
    server Rep;
    rest Ready: Req -> Busy, Box -> Ready;
    Busy: Rep -> Ready
  end;

var
  c: client of Proto;
  s: server of Stream;
  box: Box;
  n: Num;
  sum: integer;

(*@ purpose: Спросить у службы ответ на x; -1, если канал закрыт.
    modifies: c, io
*)
procedure Ask(x: integer): integer;
  var result: integer; req: Req; rep: Rep;
begin
  new(req); req.x := x; send(c, req);
  if receive(c, rep) then result := rep.y else result := -1 end;
  dispose(rep);
  return result
end Ask;

begin
  if connect(c, "/svc/crash") then
    new(box); box.count := 3; channel(box.out, s); send(c, box);
    sum := 0;
    (*@ invariant -: n пуст; sum -- сумма принятых чисел
        variant: число ещё не принятых чисел
    *)
    while receive(s, n) do sum := sum + n.v; dispose(n) end;
    dispose(n); dispose(s);
    Out.String("sum "); Out.Int(sum, 0); Out.Ln;
    Out.String("ask 5: "); Out.Int(Ask(5), 0); Out.Ln;
    Out.String("ask 500: "); Out.Int(Ask(500), 0); Out.Ln;
    if closed(c) then Out.String("closed"); Out.Ln end
  end;
  dispose(c)
end CrashClient.
