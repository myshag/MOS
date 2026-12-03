(*@ module: KTask
    kind: system
    purpose: Задачи ядра (PROCESSES.md, раздел 4; docs/KERNEL.md, раздел 9): okc_spawn --
      новая задача со своим стеком, okc_join -- главная задача ждёт, пока кончатся остальные
      (его вызывает boot.asm после тел модулей). Задачи переключаются только в блокирующих
      операциях (K-2): пока это Join и конец задачи; каналы и select -- следующий шаг.
    note: Задача 0 -- главная (стек boot.asm); остальные -- стек Size байт в закреплённом
      блоке KGc, на дне стека -- контрольное слово Canary (переполнение стека задачи --
      ловушка при переключении). Переключение -- Machine.Switch: регистры, которые сохраняет
      вызываемая функция, -- на стеке задачи, rsp -- в sp. Стек новой задачи заготовлен так,
      будто она сама отдала управление: Switch снимает нули и слово MXCSR/x87 и выходит ret в
      Start, а Start вызывает переходник задачи (Machine.Call) с окружением. У каждой задачи
      свой теневой стек сборщика: вершину текущей держит @okc.gc (Machine.Roots), вершины
      остальных -- tops, её видит KGc (Stacks). Стек кончившейся задачи освобождает
      следующая (на нём ещё выполняется сам конец задачи).
*)
module KTask;

import KGc, Machine;

const
  Max = 64;                    (* задач, включая главную *)
  Size = 100000H;              (* стек задачи: 1 МиБ *)
  Canary = 5AFE0C0DE5AFE00H;   (* контрольное слово на дне стека задачи *)
  Control = 37F00001F80H;      (* MXCSR 1F80H и слово управления x87 37FH, как при запуске *)
  None = -1;                   (* нет задачи *)

var
  sp, stack, fn, env: array Max of longint;   (* сохранённый rsp, стек, переходник, окружение *)
  tops: array Max of longint;                 (* вершины теневых стеков; у текущей -- 0 *)
  used: array Max of boolean;
  link: array Max of integer;                 (* следующая в очереди готовых *)
  head, tail, cur, dead, live: integer;       (* очередь, текущая, кончившаяся, живые *)
  joining, started: boolean;                  (* главная ждёт в Join; Init выполнен *)

(*@ purpose: Настроить таблицу задач при первом обращении: главная задача -- 0.
    modifies: used, tops, link, head, tail, cur, dead, live, joining, started, стеки KGc
    example: Init в начале Spawn и Join
*)
procedure Init;
  var i: integer;
begin
  if ~started then
    for i := 0 to Max - 1 do used[i] := false; tops[i] := 0; link[i] := None end;
    used[0] := true; cur := 0; head := None; tail := None; dead := None; live := 0;
    joining := false; started := true;
    KGc.Stacks(Machine.Adr(tops), Max)
  end
end Init;

(*@ purpose: Поставить задачу t в конец очереди готовых.
    pre 20: (t >= 0) & (t < Max) & used[t]
    modifies: link, head, tail
    example: Push(0) -- главная задача снова готова
*)
procedure Push(t: integer);
begin
  assert((t >= 0) & (t < Max) & used[t], 20);
  link[t] := None;
  if tail = None then head := t else link[tail] := t end;
  tail := t
end Push;

(*@ purpose: Снять первую задачу из очереди готовых (None -- очередь пуста).
    post 60: (result = None) or (result >= 0) & (result < Max)
    modifies: head, tail
    example: Go(Pop())
*)
procedure Pop(): integer;
  var result: integer;
begin
  result := head;
  if head # None then
    head := link[head];
    if head = None then tail := None end
  end;
  assert((result = None) or (result >= 0) & (result < Max), 60);
  return result
end Pop;

(*@ purpose: Освободить стек кончившейся задачи, если уже выполняется другая.
    modifies: dead, used, tops, память кучи
    example: Reap после переключения
*)
procedure Reap;
begin
  if (dead # None) & (dead # cur) then
    KGc.Free(stack[dead]); used[dead] := false; tops[dead] := 0; dead := None
  end
end Reap;

(*@ purpose: Отдать процессор задаче n: вершину теневого стека текущей -- в tops, вершину n
      -- в @okc.gc, стек -- Machine.Switch. Возвращается, когда на текущую переключатся снова.
    pre 20: (n >= 0) & (n < Max) & used[n] & (n # cur)
    pre 21: (cur = 0) or (Machine.Get64(stack[cur]) = Canary)
    modifies: cur, sp, tops, dead, used, @okc.gc, стеки задач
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
  Reap
end Go;

(*@ purpose: Вход новой задачи (на него выходит первый Switch): вызвать переходник с
      окружением, освободить окружение, кончить задачу и отдать процессор следующей.
    pre 20: (cur > 0) & used[cur]
    modifies: live, dead, env, очередь готовых, стеки задач, память кучи
    example: Machine.ProcAdr(Start) -- адрес возврата на стеке новой задачи
*)
procedure Start;
  var t: integer;
begin
  assert((cur > 0) & used[cur], 20);
  Reap; t := cur;
  Machine.Call(fn[t], env[t]);
  if env[t] # 0 then KGc.Free(env[t]); env[t] := 0 end;
  dec(live); dead := t;
  if joining & (live = 0) then Push(0) end;
  Go(Pop())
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
procedure Spawn(f, e: longint);
  var t: integer; top: longint;
begin
  assert((f # 0) & (Slot() < Max), 20);
  Init; t := Slot();
  stack[t] := KGc.New(Size); Machine.Put64(stack[t], Canary);
  top := (stack[t] + Size) div 16 * 16;
  Machine.Put64(top - 8, 0); Machine.Put64(top - 16, Machine.ProcAdr(Start));
  Machine.Fill(top - 64, 48, 0); Machine.Put64(top - 72, Control);
  sp[t] := top - 72; fn[t] := f; env[t] := e; tops[t] := 0; used[t] := true;
  inc(live); Push(t)
end Spawn;

(*@ purpose: okc_join: главная задача ждёт, пока не кончатся остальные (K-4: программа
      кончается, когда кончились все её задачи).
    symbol: okc_join
    pre 20: cur = 0
    post 60: live = 0
    modifies: таблица задач, очередь готовых, стеки задач, память кучи
    example: boot.asm: call okc_main, затем call okc_join
*)
procedure Join*;
begin
  assert(cur = 0, 20);
  Init;
  if live > 0 then joining := true; Go(Pop()) end;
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
