(*@ module: KProc
    kind: system
    purpose: Сон и пробуждение процессов (docs/KERNEL.md, раздел 12): процесс, все задачи
      которого ждут, спит в ядре (Sleep), пока другой процесс или ядро не разбудит его
      (Signal); если спят все живые процессы и будить их некому, первый из них просыпается с
      отметкой взаимной блокировки (K-19). Обменная куча (KXHeap) спрашивает здесь, кто
      действует (Me), и будит ждущих чужих процессов.
    note: Ядро действует не от имени процесса: Me() = -1, и все ждущие в обменной куче для
      него чужие. У процесса -- счётчик пробуждений count: Sleep(p, seen) не спит, если
      счётчик уже не seen (пробуждение пришло, пока процесс работал), иначе ждёт в
      KTask.Block задачей процесса. Процесс спит, если его задача ждёт в Sleep и счётчик не
      менялся; если так спят все живые (Begin -- End) процессы, первый получает отметку doomed,
      и его Sleep возвращает -1. Тот же интерфейс (Me, Signal, SignalAll) в процессе даёт
      kernel/user/KProc.m (системные вызовы), на Linux -- okc/xtest/gc/KProc.m.
*)
module KProc;

import KTask;

const
  Max* = 32;          (* процессов, как KUser.Max *)

var
  count, want: array Max of longint;   (* пробуждения; значение, при котором процесс спит *)
  sleeper: array Max of integer;       (* задача ядра, ждущая в Sleep, + 1 (0 -- нет) *)
  alive, doomed: array Max of boolean; (* процесс жив; отмечен взаимной блокировкой *)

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

(*@ purpose: Процесс p спит: его задача ждёт в Sleep, пробуждений не было, отметки нет.
    pre 20: (p >= 0) & (p < Max)
    modifies: -
    example: Asleep(0) после Sleep(0, 0)
*)
procedure Asleep(p: integer): boolean;
  var result: boolean;
begin
  assert((p >= 0) & (p < Max), 20);
  result := alive[p] & (sleeper[p] # 0) & (count[p] = want[p]) & ~doomed[p];
  return result
end Asleep;

(*@ purpose: Если живые процессы есть и все спят, отметить первый взаимной блокировкой и
      разбудить его (K-19).
    modifies: doomed, очередь готовых KTask
    example: Stall в Sleep и End
*)
procedure Stall;
  var p, first: integer; all: boolean;
begin
  first := -1; all := true;
  for p := Max - 1 to 0 by -1 do
    if alive[p] then first := p; all := all & Asleep(p) end
  end;
  if (first >= 0) & all then doomed[first] := true; KTask.Wake(sleeper[first] - 1) end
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
    modifies: count, want, sleeper, alive, doomed
    example: Begin(p) в KUser.Start
*)
procedure Begin*(p: integer);
begin
  assert((p >= 0) & (p < Max), 20);
  alive[p] := true; doomed[p] := false; count[p] := 0; want[p] := 0; sleeper[p] := 0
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

(*@ purpose: Процесс p, все задачи которого ждут, спит, пока счётчик пробуждений равен seen;
      результат -- новое значение счётчика или -1 (взаимная блокировка, K-19).
    pre 20: (p >= 0) & (p < Max) & alive[p]
    modifies: want, sleeper, doomed, задачи, очередь готовых KTask, io
    example: системный вызов Sleep: seen := Sleep(p, seen)
*)
procedure Sleep*(p: integer; seen: longint): longint;
  var result: longint;
begin
  assert((p >= 0) & (p < Max) & alive[p], 20);
  if (count[p] = seen) & ~doomed[p] then
    want[p] := seen; sleeper[p] := KTask.Current() + 1;
    Stall;
    (*@ invariant -: пробуждений не было, отметки нет
        variant: -
    *)
    while (count[p] = seen) & ~doomed[p] do KTask.Block(0, 0) end;
    sleeper[p] := 0
  end;
  if doomed[p] then doomed[p] := false; result := -1 else result := count[p] end;
  return result
end Sleep;

end KProc.
