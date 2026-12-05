(*@ module: Wild
    kind: system
    purpose: Процесс пишет в память ядра (адрес 1 МиБ отображён, но только для кольца 0) --
      отказ страницы: ядро сообщает о нём и кончает процесс с кодом 2; машина работает
      дальше (docs/KERNEL.md, раздел 11).
*)
module Wild;

import Machine, Out;

begin
  Out.String("before"); Out.Ln;
  Machine.Put64(100000H, 1);
  Out.String("after"); Out.Ln
end Wild.
