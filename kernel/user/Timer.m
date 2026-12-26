(*@ module: Timer
    kind: system
    purpose: Интерфейс Timer obc в процессе: миллисекунды таймера ядра (системный вызов Now,
      docs/KERNEL.md, раздел 11); в ядре тот же интерфейс даёт kernel/Timer.m.
*)
module Timer;

import Machine;

const Clock = 2;   (* номер вызова Now *)

(*@ purpose: Миллисекунд с запуска таймера (по модулю 2^31).
    post 60: result >= 0
    modifies: -
    example: Now() - t0 >= 50 через 50 мс после t0 := Now()
*)
procedure Now*(): integer;
  var result: integer;
begin
  result := short(Machine.Syscall(Clock, 0, 0, 0, 0) mod 80000000H);
  assert(result >= 0, 60);
  return result
end Now;

end Timer.
