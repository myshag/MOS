(*@ module: KProc
    kind: system
    purpose: Сон и пробуждение процессов (docs/KERNEL.md, раздел 12): процесс, все задачи
      которого ждут, спит в ядре (Sleep), пока другой процесс или ядро не разбудит его
      (Signal); если спят все живые процессы и будить их некому, первый из них просыпается с
      отметкой взаимной блокировки (K-19), а если спят только сервисы, ждущие клиентов, --
      все они просыпаются с отметкой конца (как у пускача rt/okcsys.c). Обменная куча
      (KXHeap) спрашивает здесь, кто действует (Me), и будит ждущих чужих процессов.
    note: Ядро действует не от имени процесса: Me() = -1, и все ждущие в обменной куче для
      него чужие. У процесса -- счётчик пробуждений count: Sleep(p, seen) не спит, если
      счётчик уже не seen (пробуждение пришло, пока процесс работал), иначе ждёт в
      KTask.Block задачей процесса. Процесс спит, если его задача ждёт в Sleep и счётчик не
      менялся; если так спят все живые (Begin -- End) процессы, первый, который не idle
      (простаивающий сервис), получает отметку doomed, и его Sleep возвращает -1; если все
      idle, все получают отметку stopped, и их Sleep возвращает -2. Тот же интерфейс (Me,
      Signal, SignalAll) в процессе даёт kernel/user/KProc.m (системные вызовы), на Linux --
      okc/xtest/gc/KProc.m. Вытеснение (docs/KERNEL.md, раздел 15): Tick -- тик таймера,
      прерванный в кольце 3 процесса p; когда процесс отработал Slice тиков подряд и не
      внутри участка обменной области (слово по адресу quiet[p], KIdle.Enter -- Leave),
      KTask.Yield отдаёт процессор следующей готовой задаче, а он встаёт в конец очереди.
      Процесс-драйвер спит в ожидании прерывания устройства (Sleep с режимом Device,
      docs/KERNEL.md, раздел 18): такой сон -- не взаимная блокировка, его разбудит
      прерывание; пока спит он, Stall никого не отмечает, а простой ядра ждёт прерываний
      (Waiting, KDev).
*)
module KProc;

import KTask, Machine;

const
  Max* = 32;          (* процессов, как KUser.Max *)
  Slice* = 10;        (* тиков (мс) подряд, после которых процесс уступает процессор *)
  Normal* = 0; Serving* = 1; Device* = 2;   (* режимы сна: обычный, сервис, устройство *)

var
  count, want: array Max of longint;   (* пробуждения; значение, при котором процесс спит *)
  sleeper: array Max of integer;       (* задача ядра, ждущая в Sleep, + 1 (0 -- нет) *)
  alive, doomed: array Max of boolean; (* процесс жив; отмечен взаимной блокировкой *)
  idle, stopped: array Max of boolean; (* спит простаивающий сервис; ему пора кончиться *)
  device: array Max of boolean;        (* спит драйвер, ждущий прерывания *)
  quiet: array Max of longint;         (* адрес вложенности участков процесса (0 -- нет) *)
  run: array Max of integer;           (* тиков подряд в кольце 3 *)

(*@ purpose: Номер процесса, от имени которого действует код (-1 -- ядро).
    post 60: result = -1
    modifies: -
    example: Me() = -1
*)
procedure Me*(): integer;
  var result: integer;
begin
  result := -1;
  assert(result = -1, 60);
  return result
end Me;

(*@ purpose: Процесс p спит: его задача ждёт в Sleep, пробуждений не было, отметок нет.
    pre 20: (p >= 0) & (p < Max)
    modifies: -
    example: Asleep(0) после Sleep(0, 0)
*)
procedure Asleep(p: integer): boolean;
  var result: boolean;
begin
  assert((p >= 0) & (p < Max), 20);
  result := alive[p] & (sleeper[p] # 0) & (count[p] = want[p]) & ~doomed[p] & ~stopped[p];
  return result
end Asleep;

(*@ purpose: Есть процесс-драйвер, который спит в ожидании прерывания устройства.
    modifies: -
    example: if Waiting() then ждать прерываний end -- KDev
*)
procedure Waiting*(): boolean;
  var result: boolean; p: integer;
begin
  result := false;
  for p := 0 to Max - 1 do result := result or Asleep(p) & device[p] end;
  return result
end Waiting;

(*@ purpose: Процесс p жив.
    modifies: -
    example: Alive(0) после Begin(0)
*)
procedure Alive*(p: integer): boolean;
  var result: boolean;
begin
  result := (p >= 0) & (p < Max);
  if result then result := alive[p] end;
  return result
end Alive;

(*@ purpose: Если живые процессы есть и все спят и ни один не ждёт прерывания устройства:
      первый, который не простаивающий сервис, -- взаимная блокировка (K-19); если такого нет,
      всем сервисам пора кончиться. Отмеченные процессы будятся.
    modifies: doomed, stopped, очередь готовых KTask
    example: Stall в Sleep и End
*)
procedure Stall;
  var p, first, busy: integer; all: boolean;
begin
  first := -1; busy := -1; all := ~Waiting();
  for p := Max - 1 to 0 by -1 do
    if alive[p] then
      first := p; all := all & Asleep(p);
      if ~idle[p] then busy := p end
    end
  end;
  if (first >= 0) & all & (busy >= 0) then doomed[busy] := true; KTask.Wake(sleeper[busy] - 1)
  elsif (first >= 0) & all then
    for p := 0 to Max - 1 do
      if alive[p] then stopped[p] := true; KTask.Wake(sleeper[p] - 1) end
    end
  end
end Stall;

(*@ purpose: Разбудить процесс p (не жив или вне таблицы -- ничего): счётчик + 1, его задачу
      -- в очередь готовых.
    modifies: count, очередь готовых KTask
    example: Signal(1) -- в конец процесса 1 пришло сообщение
*)
procedure Signal*(p: integer);
begin
  if (p >= 0) & (p < Max) then
    if alive[p] then
      inc(count[p]);
      if sleeper[p] # 0 then KTask.Wake(sleeper[p] - 1) end
    end
  end
end Signal;

(*@ purpose: Разбудить все живые процессы, кроме except (место в очереди имени освободилось).
    modifies: count, очередь готовых KTask
    example: SignalAll(-1) -- из ядра
*)
procedure SignalAll*(except: integer);
  var p: integer;
begin
  for p := 0 to Max - 1 do
    if p # except then Signal(p) end
  end
end SignalAll;

(*@ purpose: Процесс p начинает жить.
    pre 20: (p >= 0) & (p < Max)
    modifies: count, want, sleeper, alive, doomed, idle, stopped, device, quiet, run
    example: Begin(p) в KUser.Start
*)
procedure Begin*(p: integer);
begin
  assert((p >= 0) & (p < Max), 20);
  alive[p] := true; doomed[p] := false; idle[p] := false; stopped[p] := false;
  device[p] := false;
  count[p] := 0; want[p] := 0; sleeper[p] := 0; quiet[p] := 0; run[p] := 0
end Begin;

(*@ purpose: Процесс p кончился; если остальные живые все спят -- взаимная блокировка.
    pre 20: (p >= 0) & (p < Max)
    modifies: alive, sleeper, doomed, очередь готовых KTask
    example: End(p) в KUser.Exit
*)
procedure End*(p: integer);
begin
  assert((p >= 0) & (p < Max), 20);
  alive[p] := false; sleeper[p] := 0;
  Stall
end End;

(*@ purpose: Процесс p, все задачи которого ждут, спит, пока счётчик пробуждений равен seen
      (mode: Normal; Serving -- сервис, который ждёт клиентов; Device -- драйвер ждёт
      прерывания); результат -- новое значение счётчика, -1 (взаимная блокировка, K-19) или
      -2 (сервису пора кончиться).
    pre 20: (p >= 0) & (p < Max) & alive[p]
    post 60: result >= -2
    modifies: want, sleeper, idle, device, doomed, stopped, задачи, очередь готовых KTask, io
    example: системный вызов Sleep: seen := Sleep(p, seen, Normal)
*)
procedure Sleep*(p: integer; seen: longint; mode: integer): longint;
  var result: longint;
begin
  assert((p >= 0) & (p < Max) & alive[p], 20);
  if (count[p] = seen) & ~doomed[p] & ~stopped[p] then
    want[p] := seen; sleeper[p] := KTask.Current() + 1;
    idle[p] := mode = Serving; device[p] := mode = Device;
    Stall;
    (*@ invariant -: пробуждений не было, отметок нет
        variant: -
    *)
    while (count[p] = seen) & ~doomed[p] & ~stopped[p] do KTask.Block(0, 0) end;
    sleeper[p] := 0; idle[p] := false; device[p] := false
  end;
  if doomed[p] then doomed[p] := false; result := -1
  elsif stopped[p] then stopped[p] := false; result := -2
  else result := count[p]
  end;
  assert(result >= -2, 60);
  return result
end Sleep;

(*@ purpose: Вложенность участков обменной области процесса p -- слово по адресу a его
      пространства (KUser.Inside проверил адрес).
    pre 20: (p >= 0) & (p < Max) & alive[p]
    modifies: quiet
    example: Quiet(p, a) -- системный вызов Quiet
*)
procedure Quiet*(p: integer; a: longint);
begin
  assert((p >= 0) & (p < Max) & alive[p], 20);
  quiet[p] := a
end Quiet;

(*@ purpose: Тик таймера прервал процесс p в кольце 3 (пространство p загружено): после
      Slice тиков подряд вне участка обменной области -- уступить процессор.
    pre 20: (p >= 0) & (p < Max) & alive[p]
    modifies: run, задачи, очередь готовых KTask, CR3, TSS
    example: Tick(p) в обработчике тика KSys
*)
procedure Tick*(p: integer);
begin
  assert((p >= 0) & (p < Max) & alive[p], 20);
  inc(run[p]);
  if (run[p] >= Slice) & ((quiet[p] = 0) or (Machine.Get64(quiet[p]) = 0)) then
    run[p] := 0; KTask.Yield
  end
end Tick;

end KProc.
