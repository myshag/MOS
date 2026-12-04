(*@ module: KExit
    kind: system
    purpose: Конец работы с кодом (halt, ловушка): в ядре -- выход из QEMU записью кода в порт
      isa-debug-exit (F4h, код QEMU -- 2 * код + 1). У процесса свой модуль KExit
      (kernel/user/KExit.m: системный вызов Exit), поэтому KTrap один и тот же.
*)
module KExit;

import Machine;

const Port = 0F4H;   (* порт isa-debug-exit *)

(*@ purpose: Кончить работу машины с кодом code (без isa-debug-exit -- остановиться).
    modifies: io
    example: Stop(2)
*)
procedure Stop*(code: integer);
  var i: integer;
begin
  Machine.Out32(Port, code);
  for i := 1 to max(integer) - 1 do Machine.Cli; Machine.Hlt end
end Stop;

end KExit.
