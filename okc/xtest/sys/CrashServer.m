(*@ module: CrashServer
    kind: test
    purpose: Служба /svc/crash: пишет числа в конец канала, присланный в сообщении, отвечает
      на запросы и падает (деление на нуль) на запросе 500, держа объекты обменной кучи
      (PROCESSES.md, шаг 3: K-4 -- пускач их освобождает, клиент видит закрытый канал).
*)
module CrashServer;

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
  sv: server of Proto;
  req: Req;
  rep: Rep;
  box: Box;
  keep, n: Num;
  i: integer;
  stop: boolean;

begin
  new(keep); keep.v := 1;
  if accept(sv, "/svc/crash") then
    stop := false;
    (*@ invariant -: req, rep, box и n пусты
        variant: число сообщений, которые клиент ещё пошлёт, и 1 до закрытия
    *)
    while ~stop do
      select
      | receive(sv, req):
        new(rep); rep.y := req.x + keep.v * (100 div (100 - req.x div 5));
        dispose(req); send(sv, rep)
      | receive(sv, box):
        for i := 1 to box.count do new(n); n.v := i * 10; send(box.out, n) end;
        dispose(box)
      else stop := true
      end
    end
  end;
  dispose(sv); dispose(keep)
end CrashServer.
