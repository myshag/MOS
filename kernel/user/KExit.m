(*@ module: KExit
    kind: system
    purpose: Конец процесса с кодом (halt, ловушка, конец программы): отдать ядру
      накопленный вывод (Serial.Flush) и сделать системный вызов Exit (docs/KERNEL.md,
      раздел 11). В ядре тот же интерфейс даёт kernel/KExit.m.
*)
module KExit;

import Machine, Serial;

const Exit = 0;   (* номер вызова Exit *)

(*@ purpose: Кончить процесс с кодом code. Не возвращается.
    modifies: io
    example: Stop(2)
*)
procedure Stop*(code: integer);
  var r: longint; i: integer;
begin
  Serial.Flush;
  for i := 1 to max(integer) - 1 do r := Machine.Syscall(Exit, code, 0, 0, 0) end
end Stop;

end KExit.
