(*@ module: UStart
    kind: system
    purpose: Вход процесса (docs/KERNEL.md, раздел 11): okc_start -- на него ядро входит в
      кольцо 3. Он выполняет тела модулей программы (okc_main, адрес -- в заголовке образа),
      ждёт её задачи (KTask.Join) и кончает процесс с кодом 0, как boot.asm в ядре.
    note: Заголовок образа пишет kernel/user/user.ld с адреса Base: Magic, okc_start, конец
      данных, конец bss, okc_main.
*)
module UStart;

import KExit, KIdle, KTask, Machine;

const Base = 40000000H;   (* KVm.Low: начало образа *)

(*@ purpose: okc_start: программа процесса от начала до конца.
    symbol: okc_start
    modifies: всё состояние процесса, io
    example: ядро входит сюда Machine.User
*)
procedure Start;
begin
  KIdle.Begin;
  Machine.Call(Machine.Get64(Base + 32), 0);
  KTask.Join;
  KExit.Stop(0)
end Start;

end UStart.
