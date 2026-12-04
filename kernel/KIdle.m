(*@ module: KIdle
    kind: system
    purpose: Что делать KTask, когда все задачи ждут (docs/KERNEL.md, раздел 12): в ядре и на
      Linux будить их некому, это взаимная блокировка (K-19). В процессе тот же интерфейс
      даёт kernel/user/KIdle.m: процесс спит в ядре, пока его не разбудит другой процесс.
      Сервис (KSvc) спрашивает здесь, есть ли другие процессы (Alone) и не пора ли ему
      кончиться (Stopped), и говорит, что ждёт клиентов (Serving). Участки обменной области
      (Enter, Leave, Hush) важны только процессу, которого ядро вытесняет по таймеру
      (docs/KERNEL.md, раздел 15); ядро само не вытесняется, здесь они ничего не делают.
*)
module KIdle;

(*@ purpose: Все задачи ждут: истина -- их могли разбудить извне (проверить условия снова),
      ложь -- взаимная блокировка.
    post 60: ~result
    modifies: -
    example: if ~Idle() then ловушка deadlock end
*)
procedure Idle*(): boolean;
  var result: boolean;
begin
  result := false;
  assert(~result, 60);
  return result
end Idle;

(*@ purpose: Других процессов нет: сервис кончается, когда у него нет клиентов и других
      задач (клиентов больше не будет).
    post 60: result
    modifies: -
    example: Alone() = истина на Linux
*)
procedure Alone*(): boolean;
  var result: boolean;
begin
  result := true;
  assert(result, 60);
  return result
end Alone;

(*@ purpose: Сервис ждёт клиентов (b) или выполняет запрос (~b) -- здесь не важно.
    modifies: -
    example: Serving(true) перед ожиданием в KSvc
*)
procedure Serving*(b: boolean);
begin
end Serving;

(*@ purpose: Сервису пора кончиться -- здесь никогда.
    post 60: ~result
    modifies: -
    example: while ~Stopped() do ... end
*)
procedure Stopped*(): boolean;
  var result: boolean;
begin
  result := false;
  assert(~result, 60);
  return result
end Stopped;

(*@ purpose: Начало участка, который меняет обменную область, -- здесь ничего.
    modifies: -
    example: Enter в начале KChan.Send
*)
procedure Enter*;
begin
end Enter;

(*@ purpose: Конец участка обменной области -- здесь ничего.
    modifies: -
    example: Leave в конце KChan.Send
*)
procedure Leave*;
begin
end Leave;

(*@ purpose: Вложенность участков стала d; результат -- прежняя (здесь всегда 0).
    post 60: result = 0
    modifies: -
    example: d := Hush(0) в KTask.Block
*)
procedure Hush*(d: integer): integer;
  var result: integer;
begin
  result := 0;
  assert(result = 0, 60);
  return result
end Hush;

end KIdle.
