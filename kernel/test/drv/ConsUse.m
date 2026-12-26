(*@ module: ConsUse
    kind: main
    purpose: Клиент сервиса Cons: клавиатуру ведёт драйвер VKbd в другом процессе кольца 3
      (docs/KERNEL.md, разделы 18, 20). Знаки нажатых клавиш (ktest.sh посылает их из Console.keys
      через монитор QEMU) выводятся в COM1 до точки.
    note: Клавиатура запускается (Cons.Start) до первого вывода: монитор начинает нажимать
      клавиши, как только в COM1 появился вывод.
*)
module ConsUse;

import Cons, Out;

var c: char; n, err: integer;

begin
  Cons.Start(err);
  Out.String("keys:"); Out.Ln;
  c := 0X; n := 0;
  (*@ invariant -: выведены n прочитанных знаков, c -- последний
      variant: 100 - n
  *)
  while (c # ".") & (n < 100) do c := Cons.Read(err); Out.Char(c); inc(n) end;
  Out.Ln
end ConsUse.
