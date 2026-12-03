(*@ module: Keys
    kind: main
    purpose: Клавиатура ядра: знаки нажатых клавиш (ktest.sh посылает их из Keys.keys через
      монитор QEMU) выводятся в COM1 до точки.
*)
module Keys;

import KKbd, Out;

var c: char; n: integer;

begin
  Out.String("keys:"); Out.Ln;
  c := 0X; n := 0;
  (*@ invariant -: выведены n прочитанных знаков, c -- последний
      variant: 100 - n
  *)
  while (c # ".") & (n < 100) do c := KKbd.Read(); Out.Char(c); inc(n) end;
  Out.Ln
end Keys.
