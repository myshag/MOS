(*@ module: KSvc
    kind: system
    purpose: Сервисы в процессах MOS (PROCESSES.md, раздел 6; docs/KERNEL.md, раздел 13):
      okc_svc_call -- заглушка клиента посылает запрос и ждёт ответа, okc_svc_serve --
      сервер принимает разговоры по имени сервиса и выполняет запросы строго по одному (V-8),
      по кругу между клиентами. Перенос rt/okcproc.c на Оберон-К поверх KChan.
    note: Описатель сервиса строит okc (IrService.Describe): { i32 число состояний, i32
      число сообщений, таблица переходов, отпечаток, имя /svc/Имя, i32 число процедур n,
      функция выполнения запроса dispatch(i, блок) (у сервера), соединение (у клиента),
      функции состояния }; первые четыре поля -- контракт канала (запрос i -- сообщение i,
      ответ -- n + i). Запрос и ответ -- один блок обменной кучи: сервер выполняет процедуру
      над ним и посылает его обратно. Запрос выполняет отдельная задача (Run): если
      процедура нарушила своё предусловие (ловушка вида 15, V-6), KTrap передаёт ловушку
      сюда (Caught) -- место нарушения записывается в канал (KXHeap.CFault), запрос
      освобождается, разговор закрывается, задача кончается, а сервер продолжает работу;
      клиент, получив закрытый канал, сам даёт ловушку assertion failed с тем же местом.
      Сервер кончается, когда ядро говорит, что ждут все процессы (KIdle.Stopped), а без
      других процессов (KIdle.Alone, Linux) -- когда клиентов и других задач больше нет.
*)
module KSvc;

import KChan, KIdle, KTask, KTrap, KXHeap, Machine;

const
  SPath = 24; SProcs = 32; SDispatch = 40; SConn = 48;   (* поля описателя сервиса *)
  NameLen = 128;       (* наибольшая длина имени сервиса для KChan *)
  Max = 64;            (* разговоров у сервера *)
  Assert = 1;          (* вид ловушки okc_trap: assertion failed *)

var
  ends: array Max of longint;   (* серверные концы разговоров *)
  count, next: integer;         (* число разговоров; с какого начинать поиск запроса *)
  svc, re, rp: longint;         (* сервис; конец и блок выполняемого запроса *)
  ri, host: integer;            (* номер запроса; задача сервера *)
  busy: boolean;                (* запрос выполняется *)
  fmod: array 8 of integer;     (* у клиента: имя модуля нарушенного предусловия *)

(*@ purpose: okc_svc_call: послать сервису s запрос i (блок m) и вернуть ответ; 0 -- сервис
      недоступен (V-7), блок m тогда освобождён. Если сервер закрыл разговор из-за
      нарушенного предусловия (V-6) -- ловушка assertion failed с местом нарушения.
    symbol: okc_svc_call
    modifies: соединение s, имена, каналы, задачи, процессы, память области, io
    example: Store.Put(...) в клиенте -- Call(@"Store.%svc", 0, блок, @"M.%name", 12)
*)
procedure Call*(s: longint; i: integer; m, where: longint; at: integer): longint;
  var result, conn, ch: longint; code, line: integer;
begin
  conn := Machine.Get64(s + SConn); result := 0;
  if conn = 0 then
    conn := KChan.Connect(s, Machine.Get64(s + SPath), NameLen, where, at);
    Machine.Put64(s + SConn, conn)
  end;
  if conn = 0 then KXHeap.Dispose(m)
  else
    KChan.Send(conn, i, m, where, at);
    result := KChan.Receive(conn, short(Machine.Get32(s + SProcs)) + i, where, at);
    if result = 0 then
      ch := Machine.Get64(conn);
      code := short(Machine.Get64(ch + KXHeap.CFault));
      line := short(Machine.Get64(ch + KXHeap.CLine));
      Machine.Copy(ch + KXHeap.CMod, Machine.Adr(fmod[0]), KXHeap.ModLen);
      KXHeap.Close(conn); Machine.Put64(s + SConn, 0);
      if code # 0 then Machine.Trap(Assert, code, Machine.Adr(fmod[0]), line) end
    end
  end;
  return result
end Call;

(*@ purpose: Убрать разговор номер k из списка (на его место -- последний).
    pre 20: (k >= 0) & (k < count)
    modifies: ends, count
    example: Remove(0)
*)
procedure Remove(k: integer);
begin
  assert((k >= 0) & (k < count), 20);
  dec(count); ends[k] := ends[count]
end Remove;

(*@ purpose: Задача запроса: выполнить процедуру сервиса над блоком rp и послать его обратно
      как ответ; затем разбудить сервер.
    pre 20: busy & (svc # 0) & (re # 0) & (rp # 0)
    modifies: busy, каналы, задачи, процессы, память области, всё, что меняет процедура
      сервиса, io
    example: KTask.Spawn(Machine.ProcAdr(Run), 0)
*)
procedure Run;
begin
  assert(busy & (svc # 0) & (re # 0) & (rp # 0), 20);
  Machine.CallIP(Machine.Get64(svc + SDispatch), ri, rp);
  KChan.Send(re, short(Machine.Get32(svc + SProcs)) + ri, rp, 0, 0);
  busy := false; KTask.Wake(host)
end Run;

(*@ purpose: Перехватчик ловушки вида 15 (KTrap.Catch): в задаче запроса -- записать место
      нарушенного предусловия в канал, освободить запрос, закрыть разговор, разбудить сервер
      и кончить задачу (не возвращается); вне запроса -- вернуться (ловушка процесса).
    modifies: busy, ends, count, каналы, задачи, процессы, память области
    example: KTrap.Catch(Machine.ProcAdr(Caught))
*)
procedure Caught;
  var code, line, k: integer; name, ch: longint;
begin
  if busy & (KTask.Current() # host) then
    KTrap.Last(code, name, line); ch := Machine.Get64(re);
    Machine.Put64(ch + KXHeap.CFault, code); Machine.Put64(ch + KXHeap.CLine, line); k := 0;
    (*@ invariant -: знаки имени до k скопированы
        variant: KXHeap.ModLen - k
    *)
    while (k < KXHeap.ModLen - 1) & (Machine.Get8(name + k) # 0) do
      Machine.Put8(ch + KXHeap.CMod + k, Machine.Get8(name + k)); inc(k)
    end;
    Machine.Put8(ch + KXHeap.CMod + k, 0);
    KXHeap.Dispose(rp); KXHeap.Close(re);
    k := 0;
    (*@ invariant -: среди разговоров до k нет re
        variant: count - k
    *)
    while (k < count) & (ends[k] # re) do inc(k) end;
    if k < count then Remove(k) end;
    busy := false; KTask.Wake(host); KTask.Exit
  end
end Caught;

(*@ purpose: Принять ожидающие разговоры имени x, пока есть место.
    pre 20: x # 0
    modifies: ends, count, имена, каналы, задачи, процессы
    example: Admit(x) в начале круга сервера
*)
procedure Admit(x: longint);
  var e: longint;
begin
  assert(x # 0, 20);
  e := 1;
  (*@ invariant -: принятые разговоры -- в ends[0 .. count)
      variant: Max - count
  *)
  while (count < Max) & (e # 0) do
    e := KChan.Take(x);
    if e # 0 then ends[count] := e; inc(count) end
  end
end Admit;

(*@ purpose: Закрыть разговоры, клиенты которых ушли (закрыли канал, запросов нет).
    modifies: ends, count, каналы, задачи, процессы, память области
    example: Prune после Admit
*)
procedure Prune;
  var k: integer;
begin
  k := 0;
  (*@ invariant -: разговоры до k открыты у клиентов
      variant: count - k
  *)
  while k < count do
    if KChan.Done(ends[k]) then KXHeap.Close(ends[k]); Remove(k) else inc(k) end
  end
end Prune;

(*@ purpose: Разговор с пришедшим запросом, начиная по кругу с next; -1 -- запросов нет.
    post 60: (result >= -1) & (result < count)
    modifies: -
    example: k := Pick()
*)
procedure Pick(): integer;
  var result, j: integer;
begin
  result := -1; j := 0;
  (*@ invariant -: в разговорах next .. next + j - 1 (по кругу) запросов нет
      variant: count - j
  *)
  while (result < 0) & (j < count) do
    if KChan.Ready(ends[(next + j) mod count]) then result := (next + j) mod count end;
    inc(j)
  end;
  assert((result >= -1) & (result < count), 60);
  return result
end Pick;

(*@ purpose: Выполнить запрос разговора k отдельной задачей и дождаться её конца.
    pre 20: (k >= 0) & (k < count) & ~busy
    post 60: ~busy
    modifies: re, ri, rp, next, busy, ends, count, каналы, задачи, процессы, память области,
      всё, что меняет процедура сервиса, io
    example: Exec(Pick())
*)
procedure Exec(k: integer);
begin
  assert((k >= 0) & (k < count) & ~busy, 20);
  re := ends[k]; ri := KChan.Head(re); rp := KChan.Receive(re, ri, 0, 0);
  next := k + 1; busy := true; host := KTask.Current();
  KTask.Spawn(Machine.ProcAdr(Run), 0);
  (*@ invariant -: задача запроса ещё не кончилась
      variant: -
  *)
  while busy do KTask.Block(0, 0) end;
  assert(~busy, 60)
end Exec;

(*@ purpose: Ждать нового разговора по имени x или запроса в любом разговоре (сервис
      простаивает -- KIdle.Serving).
    pre 20: x # 0
    modifies: имена, каналы, задачи, процессы, io
    example: Wait(x), когда запросов нет
*)
procedure Wait(x: longint);
  var k: integer; w: longint;
begin
  assert(x # 0, 20);
  w := KXHeap.Waiter(); KChan.Watch(x, w);
  for k := 0 to count - 1 do Machine.Put64(ends[k] + KXHeap.EWait, w) end;
  KIdle.Serving(true); KTask.Block(0, 0); KIdle.Serving(false);
  KChan.Watch(x, 0);
  for k := 0 to count - 1 do Machine.Put64(ends[k] + KXHeap.EWait, 0) end
end Wait;

(*@ purpose: okc_svc_serve: сервер сервиса s -- после тел модулей программы. Если имя сервиса
      закреплено за другим процессом или у него другой контракт, сразу возвращается.
    symbol: okc_svc_serve
    modifies: ends, count, next, svc, re, ri, rp, host, busy, имена, каналы, задачи,
      процессы, память области, всё, что меняет процедура сервиса, io
    example: okc_main: тела модулей, затем okc_svc_serve(@"Store.%svc")
*)
procedure Serve*(s: longint);
  var x: longint; k: integer; done: boolean;
begin
  x := KChan.Claim(s, Machine.Get64(s + SPath), NameLen);
  if x # 0 then
    svc := s; count := 0; next := 0; KTrap.Catch(Machine.ProcAdr(Caught)); done := false;
    (*@ invariant -: запросы выполнены по одному, разговоры -- в ends[0 .. count)
        variant: -
    *)
    while ~done do
      Admit(x); Prune; k := Pick();
      if k >= 0 then Exec(k)
      elsif KIdle.Alone() & (count = 0) & (KTask.Live() = 0) then done := true
      else Wait(x)
      end;
      done := done or ~KChan.Owns(x, s) or KIdle.Stopped()
    end;
    for k := 0 to count - 1 do KXHeap.Close(ends[k]) end;
    count := 0; KTrap.Catch(0)
  end
end Serve;

end KSvc.
