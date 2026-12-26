(*@ module: Timer
    kind: io
    purpose: Интерфейс Timer obc в ядре: миллисекунды с запуска таймера KTimer (на Linux --
      миллисекунды процессорного времени); заменяет интерфейс из StdText, как Out и Err.
*)
module Timer;

import KTimer;

(*@ purpose: Миллисекунд с запуска таймера (по модулю 2^31).
    post 60: result >= 0
    modifies: -
    example: Now() - t0 >= 50 через 50 мс после t0 := Now()
*)
procedure Now*(): integer;
  var result: integer;
begin
  result := short(KTimer.Now() mod 80000000H);
  assert(result >= 0, 60);
  return result
end Now;

end Timer.
