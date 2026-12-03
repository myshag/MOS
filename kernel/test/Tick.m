(*@ module: Tick
    kind: main
    purpose: Таймер ядра: Timer.Now идёт (прерывания IRQ 0 приходят), 50 мс проходят.
*)
module Tick;

import Out, Timer;

var t0, t: integer;

begin
  t0 := Timer.Now(); t := t0;
  (*@ invariant -: t -- последнее значение Timer.Now()
      variant: t0 + 50 - t
  *)
  while t - t0 < 50 do t := Timer.Now() end;
  Out.String("50 ms passed"); Out.Ln
end Tick.
