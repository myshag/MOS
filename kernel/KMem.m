(*@ module: KMem
    kind: system
    purpose: Память ядра: от конца образа до конца памяти (не дальше 1 ГиБ, отображённого
      boot.asm); всю её забирает куча сборщика KGc (Region).
    note: Сведения берутся из блока загрузки boot.asm (100020h -- адрес сведений Multiboot,
      100028h -- конец образа) при первом выделении. Сведения Multiboot QEMU кладёт сразу за
      образом, поэтому куча начинается на Gap байтов дальше.
*)
module KMem;

import KTrap, Machine;

const
  Boot = 100020H;       (* блок загрузки boot.asm: за заголовком Multiboot *)
  Mapped = 40000000H;   (* отображённая память: 1 ГиБ *)
  Gap = 10000H;         (* место сведений Multiboot за образом *)
  Align = 16;           (* выравнивание начала *)

var next, limit: longint;   (* свободная память [next, limit); next = 0 -- не настроено *)

(*@ purpose: Настроить кучу по блоку загрузки и сведениям Multiboot (поле mem_upper -- КиБ
      памяти выше 1 МиБ).
    modifies: next, limit
    example: при -m 128 у QEMU: limit = 128 МиБ
*)
procedure Init;
  var info: longint;
begin
  info := Machine.Get64(Boot);
  limit := 2000000H;
  if Machine.Get32(info) mod 2 = 1 then limit := 100000H + Machine.Get32(info + 8) * 1024 end;
  if limit > Mapped then limit := Mapped end;
  next := (Machine.Get64(Boot + 8) + Gap + Align - 1) div Align * Align
end Init;

(*@ purpose: Отдать всю оставшуюся память [start, lim) куче сборщика (KGc); дальше
      свободной памяти нет.
    post 60: (start <= lim) & (next = limit)
    modifies: next, limit, start, lim
    example: Region(lo, hi) -- от конца образа до конца памяти
*)
procedure Region*(var start, lim: longint);
begin
  if next = 0 then Init end;
  start := next; lim := limit; next := limit;
  assert((start <= lim) & (next = limit), 60)
end Region;

(*@ purpose: Памяти нет: ловушка 7.
    modifies: io
    example: OutOfMemory -- Runtime error: out of memory
*)
procedure OutOfMemory*;
begin
  KTrap.Trap(7, 0, 0, 0)
end OutOfMemory;

(*@ purpose: Свободно байтов в куче.
    modifies: next, limit
    example: Free() > 0
*)
procedure Free*(): longint;
  var result: longint;
begin
  if next = 0 then Init end;
  result := limit - next;
  return result
end Free;

end KMem.
