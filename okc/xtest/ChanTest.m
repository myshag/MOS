(*@ module: ChanTest
    kind: test
    purpose: Задачи и каналы: spawn, channel, send, receive, select, closed, connect, accept
      (PROCESSES.md, раздел 4).
*)
module ChanTest;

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
  Num = linear pointer to NumDesc;
  NumDesc = record v: integer end;
  Stream = contract
    client Num;
    rest Open: Num -> Open
  end;
  Cell = pointer to CellDesc;
  CellDesc = record v: integer; junk: array 256 of integer; next: Cell end;
  Box = linear pointer to BoxDesc;
  BoxDesc = record out: client of Stream end;

var
  served: integer;

(*@ purpose: Сервер разговора s: на запрос x отвечает x * k, пока клиент не закроет канал.
    modifies: served, io
*)
procedure Server(s: server of Proto; k: integer);
  var req: Req; rep: Rep; stop: boolean;
begin
  stop := false;
  (*@ invariant -: req и rep пусты; served -- число отвеченных запросов
      variant: число запросов, которые клиент ещё пошлёт, и 1 до закрытия канала
  *)
  while ~stop do
    select
    | receive(s, req):
      new(rep); rep.y := req.x * k; dispose(req); send(s, rep); inc(served)
    | closed(s): stop := true
    else stop := true
    end
  end;
  dispose(s)
end Server;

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

(*@ purpose: Канал и задача-сервер напрямую.
    modifies: io
*)
procedure Direct;
  var c: client of Proto; s: server of Proto; i: integer;
begin
  channel(c, s); spawn Server(s, 10);
  for i := 1 to 3 do Out.Int(Ask(c, i), 4) end;
  Out.Ln;
  dispose(c)
end Direct;

(*@ purpose: Служба имени "times": принимает n клиентов, каждому -- своя задача.
    modifies: io
*)
procedure Service(n: integer);
  var s: server of Proto; i: integer;
begin
  for i := 1 to n do
    if accept(s, "times") then spawn Server(s, i) end;
    dispose(s)
  end
end Service;

(*@ purpose: Клиент службы "times" номер k.
    modifies: io
*)
procedure Client(k: integer);
  var c: client of Proto; v: integer;
begin
  if connect(c, "times") then
    v := Ask(c, 7); Out.Int(k, 0); Out.Char(":"); Out.Int(v, 0); Out.Ln
  else Out.String("no service"); Out.Ln
  end;
  dispose(c)
end Client;

(*@ purpose: Соединение по имени.
    modifies: io
*)
procedure Named;
  var c: client of Proto;
begin
  if connect(c, "times") then Out.String("too early") else Out.String("not yet") end;
  Out.Ln; dispose(c);
  spawn Service(2); spawn Client(1); spawn Client(2)
end Named;

(*@ purpose: Послать в c числа from .. from + count - 1 и закрыть канал.
    modifies: io
*)
procedure Produce(c: client of Stream; from, count: integer);
  var n: Num; i: integer;
begin
  for i := from to from + count - 1 do new(n); n.v := i; send(c, n) end;
  dispose(c)
end Produce;

(*@ purpose: Слияние двух потоков через select: сумма всех чисел.
    modifies: io
*)
procedure Merge;
  var a, b: server of Stream; ca, cb: client of Stream; n: Num; sum, got: integer;
    done: boolean;
begin
  channel(ca, a); channel(cb, b);
  spawn Produce(ca, 1, 3); spawn Produce(cb, 100, 2);
  sum := 0; got := 0; done := false;
  (*@ invariant -: n пуст; sum -- сумма got принятых чисел
      variant: число ещё не принятых чисел и 1, пока потоки не закрыты
  *)
  while ~done do
    select
    | receive(a, n): sum := sum + n.v; inc(got); dispose(n)
    | receive(b, n): sum := sum + n.v; inc(got); dispose(n)
    else done := true
    end
  end;
  Out.Int(got, 0); Out.Int(sum, 4); Out.Ln;
  dispose(a); dispose(b)
end Merge;

(*@ purpose: Конец канала в поле объекта: dispose объекта закрывает канал, сообщения в
      очереди остаются получателю.
    modifies: io
*)
procedure Boxed;
  var box: Box; s: server of Stream; n: Num;
begin
  new(box); channel(box.out, s);
  new(n); n.v := 5; send(box.out, n);
  dispose(box);
  if receive(s, n) then Out.Int(n.v, 0) end;
  dispose(n);
  if ~receive(s, n) & closed(s) then Out.String(" closed") end;
  Out.Ln; dispose(n); dispose(s)
end Boxed;

(*@ purpose: Звено конвейера: число из src плюс 1 -- в dst. Обычные объекты, созданные до
      ожидания, переживают сборку мусора на других задачах.
    modifies: io
*)
procedure Stage(src: server of Stream; dst: client of Stream);
  var n: Num; keep, c: Cell; i: integer;
begin
  keep := nil;
  (*@ invariant -: n пуст; keep -- список чисел, прошедших звено
      variant: число ещё не пришедших чисел
  *)
  while receive(src, n) do
    new(c); c.v := n.v; c.next := keep; keep := c;
    for i := 1 to 20 do new(c); c.v := i end;
    inc(n.v); send(dst, n)
  end;
  dispose(n);
  i := 0; c := keep;
  (*@ invariant -: i -- число чисел списка до c, проверенных на убывание
      variant: длина списка от c
  *)
  while (c # nil) & (c.next # nil) do
    if c.v # c.next.v + 1 then Out.String("broken") end;
    c := c.next; inc(i)
  end;
  dispose(src); dispose(dst)
end Stage;

(*@ purpose: Конвейер из stages звеньев, через который проходят count чисел.
    modifies: io
*)
procedure Pipeline(stages, count: integer);
  var first, c: client of Stream; s, t: server of Stream; n: Num; i, sum: integer;
begin
  channel(first, s);
  for i := 1 to stages do channel(c, t); spawn Stage(s, c); s := t end;
  for i := 1 to count do new(n); n.v := i; send(first, n) end;
  dispose(first); sum := 0;
  (*@ invariant -: n пуст; sum -- сумма принятых чисел
      variant: число ещё не принятых чисел
  *)
  while receive(s, n) do sum := sum + n.v; dispose(n) end;
  dispose(n); dispose(s);
  Out.Int(sum, 0); Out.Ln
end Pipeline;

begin
  served := 0;
  Direct;
  Named;
  Merge;
  Boxed;
  Pipeline(100, 50)
end ChanTest.
