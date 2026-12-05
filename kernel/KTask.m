(*@ module: KTask
    kind: system
    purpose: Задачи ядра (PROCESSES.md, раздел 4; docs/KERNEL.md, раздел 9): okc_spawn --
      новая задача со своим стеком, okc_join -- главная задача ждёт, пока кончатся остальные
      (его вызывает boot.asm после тел модулей). Задачи переключаются только в блокирующих
      операциях (K-2): Block (операции каналов KChan, Join) и конец задачи; задачу процесса
      ядро ещё вытесняет по таймеру (Yield, раздел 15). Если ждут все,
      решает KIdle: процесс спит, пока его не разбудят извне (тогда ждущие проверяют условия
      снова), а в ядре и на Linux это взаимная блокировка (K-19): ловушка с местом ожидания
      последней созданной задачи, которая ждёт в операции, как у rt/okcproc.c.
    note: Задача 0 -- главная (стек boot.asm); остальные -- стек Size байт в закреплённом
      блоке KGc, на дне стека -- контрольное слово Canary (переполнение стека задачи --
      ловушка при переключении). Переключение -- Machine.Switch: регистры, которые сохраняет
      вызываемая функция, -- на стеке задачи, rsp -- в sp. Стек новой задачи заготовлен так,
      будто она сама отдала управление: Switch снимает нули и слово MXCSR/x87 и выходит ret в
      Start, а Start вызывает переходник задачи (Machine.Call) с окружением. У каждой задачи
      свой теневой стек сборщика: вершину текущей держит @okc.gc (Machine.Roots), вершины
      остальных -- tops, её видит KGc (Stacks). Стек кончившейся задачи освобождает
      следующая (на нём ещё выполняется сам конец задачи). Задача процесса (KUser, Enter)
      живёт в своём адресном пространстве (space -- значение CR3) и имеет стек ядра trap для
      системных вызовов и прерываний в кольце 3: при переключении на неё KTask грузит CR3 и
      ставит вершину trap в TSS (rsp0) и в Machine.SysStack, а карту портов задачи ports
      (процесс-драйвер, раздел 18; 0 -- все закрыты) -- в карту TSS. Задачи без пространства --
      в пространстве ядра home. На Linux пространств нет, и эти команды не выполняются.
*)
module KTask;

import KGc, KIdle, Machine;

const
  Max* = 256;                  (* задач, включая главную *)
  Size = 40000H;               (* стек задачи: 256 КиБ *)
  TrapSize = 10000H;           (* стек ядра задачи процесса: 64 КиБ *)
  Deadlock = 14;               (* вид ловушки okc_trap: взаимная блокировка *)
  Canary = 5AFE0C0DE5AFE00H;   (* контрольное слово на дне стека задачи *)
  Control = 37F00001F80H;      (* MXCSR 1F80H и слово управления x87 37FH, как при запуске *)
  None = -1;                   (* нет задачи *)
  Map = 8192;                  (* байтов карты портов, KCpu.MapSize *)

var
  sp, stack, fn, env: array Max of longint;   (* сохранённый rsp, стек, переходник, окружение *)
  tops: array Max of longint;                 (* вершины теневых стеков; у текущей -- 0 *)
  used, queued, waiting: array Max of boolean;  (* место занято; в очереди; ждёт в Block *)
  link: array Max of integer;                 (* следующая в очереди готовых *)
  place: array Max of longint;                (* где ждёт: имя модуля (0 -- нет) *)
  line, seq: array Max of integer;            (* и строка; порядок создания *)
  space, trap: array Max of longint;          (* CR3 задачи процесса (0 -- ядро), стек ядра *)
  head, tail, cur, dead, live, count: integer; (* очередь, текущая, кончившаяся, живые *)
  newest: integer;                            (* последняя созданная задача *)
  home, loaded, rsp0: longint;                (* CR3 ядра, загруженный CR3, поле RSP0 TSS *)
  ports: array Max of longint;                (* карта портов задачи (0 -- все закрыты) *)
  iomap, shown: longint;                      (* карта портов TSS; какая в ней сейчас *)
  joining, started: boolean;                  (* главная ждёт в Join; Init выполнен *)

(*@ purpose: Настроить таблицу задач при первом обращении: главная задача -- 0.
    modifies: used, queued, waiting, tops, link, space, trap, head, tail, cur, dead, live,
      count, joining, started, стеки KGc
    example: Init в начале Spawn и Join
*)
procedure Init;
  var i: integer;
begin
  if ~started then
    for i := 0 to Max - 1 do
      used[i] := false; queued[i] := false; waiting[i] := false; tops[i] := 0; link[i] := None;
      space[i] := 0; trap[i] := 0; ports[i] := 0
    end;
    used[0] := true; cur := 0; head := None; tail := None; dead := None; live := 0; count := 0;
    joining := false; started := true;
    KGc.Stacks(Machine.Adr(tops), Max)
  end
end Init;

(*@ purpose: Поставить задачу t в конец очереди готовых.
    pre 20: (t >= 0) & (t < Max) & used[t] & ~queued[t]
    modifies: link, head, tail, queued
    example: Push(0) -- главная задача снова готова
*)
procedure Push(t: integer);
begin
  assert((t >= 0) & (t < Max) & used[t] & ~queued[t], 20);
  link[t] := None; queued[t] := true;
  if tail = None then head := t else link[tail] := t end;
  tail := t
end Push;

(*@ purpose: Снять первую задачу из очереди готовых (None -- очередь пуста).
    post 60: (result = None) or (result >= 0) & (result < Max)
    modifies: head, tail, queued
    example: Go(Pop())
*)
procedure Pop(): integer;
  var result: integer;
begin
  result := head;
  if head # None then
    queued[head] := false; head := link[head];
    if head = None then tail := None end
  end;
  assert((result = None) or (result >= 0) & (result < Max), 60);
  return result
end Pop;

(*@ purpose: Освободить стеки и карту портов кончившейся задачи, если уже выполняется другая.
    modifies: dead, used, tops, space, trap, ports, shown, память кучи
    example: Reap после переключения
*)
procedure Reap;
begin
  if (dead # None) & (dead # cur) then
    KGc.Free(stack[dead]); used[dead] := false; tops[dead] := 0; space[dead] := 0;
    if trap[dead] # 0 then KGc.Free(trap[dead]); trap[dead] := 0 end;
    if ports[dead] # 0 then
      if ports[dead] = shown then shown := -1 end;
      KGc.Free(ports[dead]); ports[dead] := 0
    end;
    dead := None
  end
end Reap;

(*@ purpose: Текущая задача получила процессор: освободить кончившуюся (Reap); если есть
      пространства процессов -- загрузить CR3 задачи (или ядра) и стек ядра для кольца 3.
    modifies: dead, used, tops, space, trap, loaded, shown, память кучи, CR3, TSS (rsp0, карта
      портов), @okc.ksp
    example: Arrive после Machine.Switch и в начале Start
*)
procedure Arrive;
  var want, top: longint;
begin
  Reap;
  if home # 0 then
    want := space[cur];
    if want = 0 then want := home end;
    if want # loaded then Machine.WriteCR(3, want); loaded := want end;
    if trap[cur] # 0 then
      top := trap[cur] + TrapSize;
      Machine.SysStack(top);
      if rsp0 # 0 then Machine.Put64(rsp0, top) end
    end;
    if (iomap # 0) & (ports[cur] # shown) then
      if ports[cur] = 0 then Machine.Fill(iomap, Map, 0FFH)
      else Machine.Copy(ports[cur], iomap, Map)
      end;
      shown := ports[cur]
    end
  end
end Arrive;

(*@ purpose: Отдать процессор задаче n: вершину теневого стека текущей -- в tops, вершину n
      -- в @okc.gc, стек -- Machine.Switch. Возвращается, когда на текущую переключатся снова.
    pre 20: (n >= 0) & (n < Max) & used[n] & (n # cur)
    pre 21: (cur = 0) or (Machine.Get64(stack[cur]) = Canary)
    modifies: cur, sp, tops, dead, used, space, trap, loaded, @okc.gc, стеки задач, CR3, TSS
    example: Go(Pop()) -- в Join и в конце задачи
*)
procedure Go(n: integer);
  var p: integer; r: longint;
begin
  assert((n >= 0) & (n < Max) & used[n] & (n # cur), 20);
  assert((cur = 0) or (Machine.Get64(stack[cur]) = Canary), 21);
  p := cur; r := Machine.Roots();
  tops[p] := Machine.Get64(r); Machine.Put64(r, tops[n]); tops[n] := 0; cur := n;
  Machine.Switch(sp[p], sp[n]);
  Arrive
end Go;

(*@ purpose: Разбудить все ждущие задачи (место в очереди connect освободилось) -- от
      последней созданной к первой, главная -- последней, как wake_all rt/okcproc.c.
    modifies: очередь готовых
    example: WakeAll после accept
*)
procedure WakeAll*;
  var t, best, last: integer;
begin
  last := max(integer);
  (*@ invariant -: разбужены ждущие задачи с порядком создания не меньше last
      variant: last
  *)
  repeat
    best := None;
    for t := 0 to Max - 1 do
      if used[t] & waiting[t] & ~queued[t] & (seq[t] < last)
          & ((best = None) or (seq[t] > seq[best])) then
        best := t
      end
    end;
    if best # None then last := seq[best]; Push(best) end
  until best = None
end WakeAll;

(*@ purpose: Взаимная блокировка (K-19): ловушка с местом ожидания последней созданной
      задачи, которая ждёт в операции (как у rt/okcproc.c), иначе -- с местом where, at.
    modifies: io
    example: receive из канала, у которого нет собеседника, -- deadlock on line 22
*)
procedure Stuck(where: longint; at: integer);
  var t, best: integer;
begin
  best := None;
  for t := 0 to Max - 1 do
    if used[t] & waiting[t] & (place[t] # 0) & ((best = None) or (seq[t] > seq[best])) then
      best := t
    end
  end;
  if best # None then where := place[best]; at := line[best] end;
  Machine.Trap(Deadlock, 0, where, at)
end Stuck;

(*@ purpose: Отдать процессор следующей готовой задаче; если готовых нет -- ждать в KIdle и
      разбудить все ждущие, а если KIdle говорит, что будить некому, -- взаимная блокировка
      (место where, at -- у ждущей без места в операции).
    modifies: cur, sp, tops, dead, used, очередь готовых, @okc.gc, стеки задач, io
    example: Next(0, 0) в конце задачи
*)
procedure Next(where: longint; at: integer);
  var n: integer;
begin
  n := Pop();
  (*@ invariant -: готовых задач нет, их могли разбудить
      variant: -
  *)
  while (n = None) & KIdle.Idle() do WakeAll; n := Pop() end;
  if n = None then Stuck(where, at)
  elsif n # cur then Go(n)
  end
end Next;

(*@ purpose: Текущая задача ждёт, пока её не разбудят (Wake); where -- адрес имени модуля
      (0 -- ожидание не в операции), at -- строка. Пробуждение может быть ложным: условие
      ожидания проверяет вызывающий.
    modifies: waiting, place, line, cur, sp, tops, dead, used, очередь готовых, @okc.gc,
      стеки задач, io
    example: while очередь пуста do Block(where, line) end
*)
procedure Block*(where: longint; at: integer);
  var t, d: integer;
begin
  Init; t := cur; d := KIdle.Hush(0);
  waiting[t] := true; place[t] := where; line[t] := at;
  Next(where, at);
  waiting[t] := false; place[t] := 0; d := KIdle.Hush(d)
end Block;

(*@ purpose: Уступить процессор (вытеснение задачи процесса по таймеру, docs/KERNEL.md,
      раздел 15): если есть готовые задачи, текущая встаёт в конец очереди, а процессор
      получает первая; иначе ничего.
    modifies: cur, sp, tops, dead, used, очередь готовых, @okc.gc, стеки задач, CR3, TSS
    example: Yield в KProc.Tick
*)
procedure Yield*;
  var n: integer;
begin
  Init; n := Pop();
  if n # None then Push(cur); Go(n) end
end Yield;

(*@ purpose: Разбудить задачу t, если она ждёт в Block и ещё не в очереди готовых.
    pre 20: (t >= 0) & (t < Max)
    modifies: очередь готовых
    example: Wake(e.wtask - 1) -- в конец пришло сообщение
*)
procedure Wake*(t: integer);
begin
  assert((t >= 0) & (t < Max), 20);
  if used[t] & waiting[t] & ~queued[t] then Push(t) end
end Wake;

(*@ purpose: Номер текущей задачи (0 -- главная).
    post 60: (result >= 0) & (result < Max)
    modifies: -
    example: e.wtask := Current() + 1
*)
procedure Current*(): integer;
  var result: integer;
begin
  result := cur;
  assert((result >= 0) & (result < Max), 60);
  return result
end Current;

(*@ purpose: Кончить текущую задачу и отдать процессор следующей; её стеки освободит
      следующая (Reap). Не возвращается.
    pre 20: (cur > 0) & used[cur]
    modifies: live, dead, очередь готовых, стеки задач, память кучи, io
    example: Exit в конце Start и в KUser.Exit (конец процесса)
*)
procedure Exit*;
begin
  assert((cur > 0) & used[cur], 20);
  dec(live); dead := cur;
  if joining & (live = 0) then Wake(0) end;
  Next(0, 0)
end Exit;

(*@ purpose: Текущая задача переходит в адресное пространство cr3 (процесса, KVm) и получает
      стек ядра для системных вызовов и прерываний в кольце 3 (если его ещё нет).
    pre 20: (cur > 0) & used[cur] & (cr3 > 0)
    modifies: home, loaded, space, trap, CR3, TSS, @okc.ksp, память кучи
    example: Enter(KVm.New(...)) в начале задачи процесса
*)
procedure Enter*(cr3: longint);
begin
  assert((cur > 0) & used[cur] & (cr3 > 0), 20);
  if home = 0 then home := Machine.ReadCR(3); loaded := home end;
  space[cur] := cr3;
  if trap[cur] = 0 then trap[cur] := KGc.New(TrapSize) end;
  Arrive
end Enter;

(*@ purpose: Текущая задача возвращается в пространство ядра (его пространство можно
      освободить).
    pre 20: (cur > 0) & used[cur]
    modifies: space, loaded, CR3
    example: Leave; KVm.Free(sp) в конце процесса
*)
procedure Leave*;
begin
  assert((cur > 0) & used[cur], 20);
  space[cur] := 0;
  if home # 0 then Machine.WriteCR(3, home); loaded := home end
end Leave;

(*@ purpose: Адрес поля RSP0 в TSS (KCpu.Rsp0): туда KTask пишет вершину стека ядра задачи.
    pre 20: a > 0
    modifies: rsp0
    example: Kernel(KCpu.Rsp0())
*)
procedure Kernel*(a: longint);
begin
  assert(a > 0, 20);
  rsp0 := a
end Kernel;

(*@ purpose: Адрес карты портов TSS (KCpu.IoMap): туда KTask пишет карту задачи.
    pre 20: a > 0
    modifies: iomap
    example: IoMap(KCpu.IoMap())
*)
procedure IoMap*(a: longint);
begin
  assert(a > 0, 20);
  iomap := a
end IoMap;

(*@ purpose: Открыть задаче t кольцу 3 порты [port, port + n) (процесс-драйвер, KDev): её карта
      портов (закреплённый блок KGc; сначала все порты закрыты) -- бит 0 у этих портов;
      действует со следующего переключения на t. Карту освобождает конец задачи.
    pre 20: (t > 0) & (t < Max) & used[t]
    pre 21: (port >= 0) & (n > 0) & (port + n <= 10000H)
    modifies: ports, shown, память кучи
    example: Open(t, 0C040H, 64)
*)
procedure Open*(t, port, n: integer);
  var m, a, bit: longint; i: integer;
begin
  assert((t > 0) & (t < Max) & used[t], 20);
  assert((port >= 0) & (n > 0) & (port + n <= 10000H), 21);
  if ports[t] = 0 then ports[t] := KGc.New(Map); Machine.Fill(ports[t], Map, 0FFH) end;
  m := ports[t];
  for i := port to port + n - 1 do
    a := m + i div 8; bit := ash(1, i mod 8);
    Machine.Put8(a, Machine.Get8(a) - Machine.Get8(a) div bit mod 2 * bit)
  end;
  shown := -1
end Open;

(*@ purpose: Последняя созданная задача (её номер -- для KUser после Spawn).
    modifies: -
    example: Spawn(f, 0); t := Newest()
*)
procedure Newest*(): integer;
  var result: integer;
begin
  result := newest;
  return result
end Newest;

(*@ purpose: Вход новой задачи (на него выходит первый Switch): вызвать переходник с
      окружением, освободить окружение, кончить задачу и отдать процессор следующей.
    pre 20: (cur > 0) & used[cur]
    modifies: live, dead, env, очередь готовых, стеки задач, память кучи, io
    example: Machine.ProcAdr(Start) -- адрес возврата на стеке новой задачи
*)
procedure Start;
  var t: integer;
begin
  assert((cur > 0) & used[cur], 20);
  Arrive; t := cur;
  Machine.Call(fn[t], env[t]);
  if env[t] # 0 then KGc.Free(env[t]); env[t] := 0 end;
  Exit
end Start;

(*@ purpose: Свободное место в таблице задач (Max -- мест нет).
    post 60: (result >= 1) & (result <= Max)
    modifies: -
    example: Slot() = 1 до первого spawn
*)
procedure Slot(): integer;
  var result: integer;
begin
  result := 1;
  (*@ invariant -: места 1 .. result - 1 заняты
      variant: Max - result
  *)
  while (result < Max) & used[result] do inc(result) end;
  assert((result >= 1) & (result <= Max), 60);
  return result
end Slot;

(*@ purpose: okc_spawn: новая задача, которая вызовет переходник f с окружением e (блок
      okc_new или 0); она ждёт в очереди готовых.
    symbol: okc_spawn
    pre 20: (f # 0) & (Slot() < Max)
    modifies: таблица задач, очередь готовых, память кучи
    example: spawn Worker(s) -- Spawn(@okc.task.12, окружение)
*)
procedure Spawn*(f, e: longint);
  var t: integer; top: longint;
begin
  assert((f # 0) & (Slot() < Max), 20);
  Init; t := Slot();
  stack[t] := KGc.New(Size); Machine.Put64(stack[t], Canary);
  top := (stack[t] + Size) div 16 * 16;
  Machine.Put64(top - 8, 0); Machine.Put64(top - 16, Machine.ProcAdr(Start));
  Machine.Fill(top - 64, 48, 0); Machine.Put64(top - 72, Control);
  sp[t] := top - 72; fn[t] := f; env[t] := e; tops[t] := 0; used[t] := true;
  waiting[t] := false; place[t] := 0; inc(count); seq[t] := count; newest := t;
  inc(live); Push(t)
end Spawn;

(*@ purpose: okc_join: главная задача ждёт, пока не кончатся остальные (K-4: программа
      кончается, когда кончились все её задачи).
    symbol: okc_join
    pre 20: cur = 0
    post 60: live = 0
    modifies: таблица задач, очередь готовых, стеки задач, память кучи, io
    example: boot.asm: call okc_main, затем call okc_join
*)
procedure Join*;
begin
  assert(cur = 0, 20);
  Init;
  joining := true;
  (*@ invariant -: главная ждёт, пока live > 0
      variant: live
  *)
  while live > 0 do Block(0, 0) end;
  joining := false;
  assert(live = 0, 60)
end Join;

(*@ purpose: Число живых задач, кроме главной.
    modifies: -
    example: Live() = 0 после Join
*)
procedure Live*(): integer;
  var result: integer;
begin
  result := live;
  return result
end Live;

end KTask.
