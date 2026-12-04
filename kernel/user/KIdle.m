(*@ module: KIdle
    kind: system
    purpose: Все задачи процесса ждут (docs/KERNEL.md, раздел 12): процесс сбрасывает вывод и
      спит в ядре (системный вызов Sleep, KProc.Sleep), пока его не разбудит другой процесс
      или ядро; ядро говорит и о взаимной блокировке процессов (K-19).
    note: seen -- последнее значение счётчика пробуждений: пробуждение, пришедшее, пока
      процесс работал, не теряется -- Sleep тогда сразу возвращается.
*)
module KIdle;

import Machine, Serial;

const
  Sleep = 7;          (* KSys.Sleep *)

var
  seen: longint;      (* счётчик пробуждений, который процесс уже видел *)

(*@ purpose: Спать до пробуждения: истина -- разбудили (задачам проверить условия снова),
      ложь -- взаимная блокировка.
    modifies: seen, io
    example: if ~Idle() then ловушка deadlock end
*)
procedure Idle*(): boolean;
  var result: boolean; r: longint;
begin
  Serial.Flush;
  r := Machine.Syscall(Sleep, seen, 0, 0, 0); result := r >= 0;
  if result then seen := r end;
  return result
end Idle;

end KIdle.
