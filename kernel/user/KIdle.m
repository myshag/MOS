(*@ module: KIdle
    kind: system
    purpose: Все задачи процесса ждут (docs/KERNEL.md, раздел 12): процесс сбрасывает вывод и
      спит в ядре (системный вызов Sleep, KProc.Sleep), пока его не разбудит другой процесс
      или ядро; ядро говорит и о взаимной блокировке процессов (K-19), и о том, что сервису,
      ждущему клиентов, пора кончиться (ждут все процессы, раздел 14).
    note: seen -- последнее значение счётчика пробуждений: пробуждение, пришедшее, пока
      процесс работал, не теряется -- Sleep тогда сразу возвращается.
*)
module KIdle;

import Machine, Serial;

const
  Sleep = 7;          (* KSys.Sleep *)
  Doomed = -1; Stop = -2;   (* ответы Sleep: взаимная блокировка, сервису пора кончиться *)

var
  seen: longint;      (* счётчик пробуждений, который процесс уже видел *)
  serving: boolean;   (* сервис ждёт клиентов *)
  stopped: boolean;   (* сервису пора кончиться *)

(*@ purpose: Спать до пробуждения: истина -- разбудили (задачам проверить условия снова),
      ложь -- взаимная блокировка.
    modifies: seen, stopped, io
    example: if ~Idle() then ловушка deadlock end
*)
procedure Idle*(): boolean;
  var result: boolean; r, s: longint;
begin
  Serial.Flush;
  s := 0;
  if serving then s := 1 end;
  r := Machine.Syscall(Sleep, seen, s, 0, 0); result := r # Doomed;
  if r = Stop then stopped := true elsif r >= 0 then seen := r end;
  return result
end Idle;

(*@ purpose: Другие процессы есть (их запускает пускач): клиенты могут прийти позже.
    post 60: ~result
    modifies: -
    example: Alone() = ложь
*)
procedure Alone*(): boolean;
  var result: boolean;
begin
  result := false;
  assert(~result, 60);
  return result
end Alone;

(*@ purpose: Сервис ждёт клиентов (b) или выполняет запрос (~b): ядро различает простой
      сервисов и взаимную блокировку.
    modifies: serving
    example: Serving(true) перед ожиданием в KSvc
*)
procedure Serving*(b: boolean);
begin
  serving := b
end Serving;

(*@ purpose: Ждут все процессы, и сервису пора кончиться.
    modifies: -
    example: while ~Stopped() do ... end
*)
procedure Stopped*(): boolean;
  var result: boolean;
begin
  result := stopped;
  return result
end Stopped;

end KIdle.
