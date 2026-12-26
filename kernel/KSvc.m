(*@ module: KSvc
    kind: system
    purpose: Сервисы в процессах MOS (PROCESSES.md, раздел 6; docs/KERNEL.md, раздел 14):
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
      Замена на ходу (D-5): если у имени есть наследник (KChan.Bind "+имя"), сервер после
      первого выполненного запроса (или в конце) отдаёт ему имя с блоком передачи -- блок
      KXMem [отпечаток состояния, его размер, число разговоров, концы, копия переменных
      программы (функция состояния okc, V-11)]; наследник ждёт, пока имя станет его, и
      продолжает разговоры с тем же состоянием, если отпечаток тот же.
      Состояние (V-11): сервер, который не наследник, при старте восстанавливает переменные
      программы из хранилища (KIdle.Load, ключ -- путь имени), а кончаясь владельцем имени,
      сохраняет их (KIdle.Save) -- запись [отпечаток, размер, копия], как файл состояния
      rt/okcproc.c (docs/KERNEL.md, раздел 16).
*)
module KSvc;

import KChan, KIdle, KTask, KTrap, KXHeap, KXMem, Machine;

const
  SPath = 24; SProcs = 32; SDispatch = 40; SConn = 48;   (* поля описателя сервиса *)
  SState = 56; SStateFp = 64;
  Hand = 24;           (* блок передачи: концы -- с Hand, за ними копия состояния *)
  StateIn = 0; StateOut = 1; StateSize = 2;   (* операции функции состояния @okc_state *)
  Key = 48;            (* наибольшая длина ключа хранилища (KStore.Key) *)
  NameLen = 128;       (* наибольшая длина имени сервиса для KChan *)
  Max = 64;            (* разговоров у сервера *)
  Assert = 1;          (* вид ловушки okc_trap: assertion failed *)

var
  ends: array Max of longint;   (* серверные концы разговоров *)
  count, next: integer;         (* число разговоров; с какого начинать поиск запроса *)
  served: integer;              (* выполнено запросов *)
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
  KIdle.Enter;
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
  KIdle.Leave;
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
  var code, line, k, d: integer; name, ch: longint;
begin
  if busy & (KTask.Current() # host) then
    d := KIdle.Hush(1); KTrap.Last(code, name, line); ch := Machine.Get64(re);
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
    busy := false; KTask.Wake(host); d := KIdle.Hush(0); KTask.Exit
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
    modifies: re, ri, rp, next, busy, served, ends, count, каналы, задачи, процессы, память области,
      всё, что меняет процедура сервиса, io
    example: Exec(Pick())
*)
procedure Exec(k: integer);
begin
  assert((k >= 0) & (k < count) & ~busy, 20);
  re := ends[k]; ri := KChan.Head(re); rp := KChan.Receive(re, ri, 0, 0);
  next := k + 1; busy := true; host := KTask.Current(); inc(served);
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

(*@ purpose: Отдать имя x наследнику (D-5): разговоры (теперь его) и копию состояния
      программы -- в блоке передачи.
    pre 20: (x # 0) & (KChan.Heir(x) >= 2)
    post 60: count = 0
    modifies: ends, count, имена, каналы, процессы, память области
    example: Handoff(x) после первого запроса, если есть наследник
*)
procedure Handoff(x: longint);
  var h, st, fp, n, r: longint; heir, k: integer;
begin
  assert((x # 0) & (KChan.Heir(x) >= 2), 20);
  st := Machine.Get64(svc + SState); fp := 0; n := 0;
  if st # 0 then fp := Machine.Get64(Machine.Get64(svc + SStateFp)) end;
  if fp # 0 then n := Machine.CallPI(st, 0, StateSize) end;
  heir := KChan.Heir(x);
  h := KXMem.New(Hand + 8 * count + n, KXMem.Name, heir);
  Machine.Put64(h, fp); Machine.Put64(h + 8, n); Machine.Put64(h + 16, count);
  for k := 0 to count - 1 do
    Machine.Put64(h + Hand + 8 * k, ends[k]); KXHeap.Hold(ends[k], heir);
    Machine.Put64(ends[k] + KXHeap.EWait, 0)
  end;
  if n > 0 then r := Machine.CallPI(st, h + Hand + 8 * count, StateOut) end;
  count := 0; KChan.Pass(x, h);
  assert(count = 0, 60)
end Handoff;

(*@ purpose: Наследник имени x (D-5): ждать, пока сервер отдаст имя (или кончится), и
      принять разговоры и состояние программы, если её отпечаток тот же.
      Результат -- блок передачи был.
    pre 20: (x # 0) & (svc # 0) & (count = 0)
    modifies: ends, count, имена, задачи, процессы, переменные программы, память области, io
    example: heir := Inherit(x) в начале Serve у наследника
*)
procedure Inherit(x: longint): boolean;
  var result: boolean; h, st, n, r: longint; k: integer;
begin
  assert((x # 0) & (svc # 0) & (count = 0), 20);
  KIdle.Serving(true);
  (*@ invariant -: имя ещё у другого сервера, ждут не все процессы
      variant: -
  *)
  while (KChan.Server(x) # KXHeap.Mine()) & (KChan.Server(x) # 0) & ~KIdle.Stopped() do
    KTask.Block(0, 0)
  end;
  KIdle.Serving(false);
  h := KChan.Taken(x); result := h # 0;
  if h # 0 then
    count := short(Machine.Get64(h + 16));
    for k := 0 to count - 1 do ends[k] := Machine.Get64(h + Hand + 8 * k) end;
    st := Machine.Get64(svc + SState); n := Machine.Get64(h + 8);
    if (st # 0) & (Machine.Get64(h) # 0) then
      if (Machine.Get64(h) = Machine.Get64(Machine.Get64(svc + SStateFp)))
          & (n = Machine.CallPI(st, 0, StateSize)) then
        r := Machine.CallPI(st, h + Hand + 8 * count, StateIn)
      end
    end;
    KXMem.Release(h)
  end;
  return result
end Inherit;

(*@ purpose: Сохранить (out) или восстановить (~out) переменные программы сервиса в хранилище
      (KIdle.Save, Load) под ключом -- путём имени: запись [отпечаток, размер, копия];
      восстанавливается только запись того же отпечатка и размера. Без функции состояния или
      отпечатка, с путём длиннее Key -- ничего.
    pre 20: svc # 0
    modifies: переменные программы, память области, io, диск
    example: Keep(false) при старте сервера, Keep(true) в конце
*)
procedure Keep(out: boolean);
  var st, fp, n, h, r, path: longint; k: integer; ok: boolean;
begin
  assert(svc # 0, 20);
  st := Machine.Get64(svc + SState); fp := 0; path := Machine.Get64(svc + SPath); k := 0;
  if st # 0 then fp := Machine.Get64(Machine.Get64(svc + SStateFp)) end;
  (*@ invariant -: знаки пути до k -- не 0X
      variant: Key - k
  *)
  while (k <= Key) & (Machine.Get8(path + k) # 0) do inc(k) end;
  if (fp # 0) & (k > 0) & (k <= Key) then
    n := Machine.CallPI(st, 0, StateSize);
    h := KXMem.New(16 + n, KXMem.Name, KXHeap.Mine());
    if out then
      Machine.Put64(h, fp); Machine.Put64(h + 8, n); r := Machine.CallPI(st, h + 16, StateOut);
      ok := KIdle.Save(path, k, h, 16 + n)
    elsif (KIdle.Load(path, k, h, 16 + n) = 16 + n) & (Machine.Get64(h) = fp)
        & (Machine.Get64(h + 8) = n) then
      r := Machine.CallPI(st, h + 16, StateIn)
    end;
    KXMem.Release(h)
  end
end Keep;

(*@ purpose: Шаг сервера имени x: принять разговоры и выполнить один запрос или ждать;
      результат -- пора кончаться (без других процессов -- клиентов и задач нет).
    pre 20: x # 0
    modifies: ends, count, next, served, re, ri, rp, host, busy, каналы, задачи, процессы, io
    example: done := Step(x)
*)
procedure Step(x: longint): boolean;
  var result: boolean; k: integer;
begin
  assert(x # 0, 20);
  result := false; Admit(x); Prune; k := Pick();
  if k >= 0 then Exec(k)
  elsif KIdle.Alone() & (count = 0) & (KTask.Live() = 0) then result := true
  else Wait(x)
  end;
  return result
end Step;

(*@ purpose: okc_svc_serve: сервер сервиса s -- после тел модулей программы. Наследник имени
      сначала принимает его от сервера (Inherit), другой сервер восстанавливает состояние
      (Keep), а кончаясь владельцем имени, сохраняет его. Если имя закреплено за другим
      процессом или у него другой контракт, сразу возвращается.
    symbol: okc_svc_serve
    modifies: ends, count, next, served, svc, re, ri, rp, host, busy, имена, каналы, задачи,
      процессы, память области, всё, что меняет процедура сервиса, io
    example: okc_main: тела модулей, затем okc_svc_serve(@"Store.%svc")
*)
procedure Serve*(s: longint);
  var x: longint; k: integer; done, heir: boolean;
begin
  KIdle.Enter;
  svc := s; count := 0; next := 0; served := 0;
  x := KChan.Named(Machine.Get64(s + SPath), NameLen); heir := KChan.Heir(x) = KXHeap.Mine();
  if heir or (KChan.Server(x) = KXHeap.Mine()) then heir := Inherit(x) or heir end;
  x := KChan.Claim(s, Machine.Get64(s + SPath), NameLen);
  if x # 0 then
    if ~heir then Keep(false) end;
    KTrap.Catch(Machine.ProcAdr(Caught)); done := false;
    (*@ invariant -: запросы выполнены по одному, разговоры -- в ends[0 .. count)
        variant: -
    *)
    while ~done do
      if (KChan.Heir(x) # 0) & (served > 0) then Handoff(x); done := true
      else done := Step(x)
      end;
      done := done or ~KChan.Owns(x, s) or KIdle.Stopped()
    end;
    if (KChan.Heir(x) # 0) & KChan.Owns(x, s) then Handoff(x) end;
    if KChan.Owns(x, s) then Keep(true) end;
    for k := 0 to count - 1 do KXHeap.Close(ends[k]) end;
    count := 0; KTrap.Catch(0)
  end;
  KIdle.Leave
end Serve;

end KSvc.
