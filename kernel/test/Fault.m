(*@ module: Fault
    kind: system
    purpose: Исключение процессора в ядре: запись за отображённым 1 ГиБ -- отказ страницы,
      сообщение в COM2 и код 2, как у ловушки.
*)
module Fault;

import Machine, Out;

begin
  Out.String("before"); Out.Ln;
  Machine.Put64(40000000H, 1);
  Out.String("after"); Out.Ln
end Fault.
