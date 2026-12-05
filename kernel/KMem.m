(*@ module: KMem
    kind: system
    purpose: Память ядра: от конца образа и модулей Multiboot до конца памяти (не дальше 1 ГиБ,
      отображённого boot.asm). Нижнюю треть забирает куча сборщика KGc (Region), среднюю --
      обменная куча KXMem (Exchange, края -- по 2 МиБ: её большие страницы отображаются в
      процессы), верхнюю -- страницы процессов KFrame (Pages). Модули Multiboot (образы
      процессов, QEMU -initrd) -- Modules, Module, Name.
    note: Сведения берутся из блока загрузки boot.asm (100020h -- адрес сведений Multiboot,
      100028h -- конец образа) при первом обращении. Строки Multiboot QEMU кладёт сразу за
      образом и модулями, поэтому куча начинается на Gap байтов дальше.
*)
module KMem;

import KTrap, Machine;

const
  Boot = 100020H;       (* блок загрузки boot.asm: за заголовком Multiboot *)
  Mapped = 40000000H;   (* отображённая память: 1 ГиБ *)
  Gap = 10000H;         (* место сведений Multiboot за образом *)
  Page = 1000H;         (* выравнивание начала и границы куч *)
  Mods = 8;             (* бит флагов Multiboot: есть модули *)
  Large = 200000H;      (* большая страница: края обменной кучи *)

var
  next, split, limit: longint;   (* куча [next, xlo), страницы [split, limit) *)
  xlo, xhi: longint;             (* обменная куча [xlo, xhi) между ними *)
  given, paged: boolean;          (* куча и страницы отданы *)

(*@ purpose: Адрес описателя модуля Multiboot номер i (16 байтов: начало, конец, строка); 0 --
      модулей нет.
    pre 20: i >= 0
    modifies: -
    example: Entry(0) -- первый модуль -initrd
*)
procedure Entry(i: integer): longint;
  var result, info: longint;
begin
  assert(i >= 0, 20);
  info := Machine.Get64(Boot); result := 0;
  if (Machine.Get32(info) div Mods mod 2 = 1) & (i < Machine.Get32(info + 20)) then
    result := Machine.Get32(info + 24) + 16 * i
  end;
  return result
end Entry;

(*@ purpose: Настроить память по блоку загрузки и сведениям Multiboot (поле mem_upper -- КиБ
      памяти выше 1 МиБ): начало -- за образом и модулями, треть -- куче, треть -- обменной
      куче.
    modifies: next, split, limit, xlo, xhi
    example: при -m 128 у QEMU: limit = 128 МиБ
*)
procedure Init;
  var info, low: longint; i: integer;
begin
  info := Machine.Get64(Boot);
  limit := 2000000H;
  if Machine.Get32(info) mod 2 = 1 then limit := 100000H + Machine.Get32(info + 8) * 1024 end;
  if limit > Mapped then limit := Mapped end;
  low := Machine.Get64(Boot + 8); i := 0;
  (*@ invariant -: low -- не ниже концов модулей до i
      variant: -
  *)
  while Entry(i) # 0 do
    if Machine.Get32(Entry(i) + 4) > low then low := Machine.Get32(Entry(i) + 4) end;
    inc(i)
  end;
  next := (low + Gap + Page - 1) div Page * Page;
  xlo := (next + (limit - next) div 3 + Large - 1) div Large * Large;
  xhi := (next + (limit - next) div 3 * 2) div Large * Large;
  if xhi <= xlo then xhi := xlo + Large end;
  split := xhi
end Init;

(*@ purpose: Отдать нижнюю треть свободной памяти [start, lim) куче сборщика (KGc); второй
      раз -- пустая область.
    post 60: start <= lim
    modifies: next, split, limit, xlo, xhi, given, start, lim
    example: Region(lo, hi) -- от конца образа до трети памяти
*)
procedure Region*(var start, lim: longint);
begin
  if next = 0 then Init end;
  start := next; lim := xlo;
  if given then lim := start end;
  given := true;
  assert(start <= lim, 60)
end Region;

(*@ purpose: Отдать верхнюю треть свободной памяти [start, lim) страницам процессов
      (KFrame); второй раз -- пустая область.
    post 60: start <= lim
    modifies: next, split, limit, xlo, xhi, paged, start, lim
    example: Pages(lo, hi) -- от двух третей до конца памяти
*)
procedure Pages*(var start, lim: longint);
begin
  if next = 0 then Init end;
  start := split; lim := limit;
  if paged then lim := start end;
  paged := true;
  assert(start <= lim, 60)
end Pages;

(*@ purpose: Область обменной кучи [start, lim) (KXMem) -- всегда одна и та же; края -- по
      2 МиБ.
    post 60: (start < lim) & (start mod Large = 0) & (lim mod Large = 0)
    modifies: next, split, limit, xlo, xhi, start, lim
    example: Exchange(lo, hi) -- средняя треть памяти
*)
procedure Exchange*(var start, lim: longint);
begin
  if next = 0 then Init end;
  start := xlo; lim := xhi;
  assert((start < lim) & (start mod Large = 0) & (lim mod Large = 0), 60)
end Exchange;

(*@ purpose: Число модулей Multiboot.
    post 60: result >= 0
    modifies: -
    example: Modules() = 2 при -initrd "a.bin,b.bin"
*)
procedure Modules*(): integer;
  var result: integer;
begin
  result := 0;
  (*@ invariant -: модули до result есть
      variant: -
  *)
  while Entry(result) # 0 do inc(result) end;
  assert(result >= 0, 60);
  return result
end Modules;

(*@ purpose: Начало и длина в байтах модуля Multiboot номер i.
    pre 20: (i >= 0) & (i < Modules())
    post 60: (start > 0) & (n >= 0)
    modifies: start, n
    example: Module(0, a, n) -- образ первого процесса
*)
procedure Module*(i: integer; var start, n: longint);
begin
  assert((i >= 0) & (i < Modules()), 20);
  start := Machine.Get32(Entry(i)); n := Machine.Get32(Entry(i) + 4) - start;
  assert((start > 0) & (n >= 0), 60)
end Module;

(*@ purpose: Строка модуля Multiboot номер i (у QEMU -- имя файла и слова после него) в s
      (лишнее отбрасывается, на конце -- 0X).
    pre 20: (i >= 0) & (i < Modules()) & (len(s) > 0)
    modifies: s
    example: Name(0, s): s = "build/Echo.app"
*)
procedure Name*(i: integer; var s: array of char);
  var a: longint; k: integer;
begin
  assert((i >= 0) & (i < Modules()) & (len(s) > 0), 20);
  a := Machine.Get32(Entry(i) + 8); k := 0;
  (*@ invariant -: в s[0..k) -- первые знаки строки
      variant: len(s) - k
  *)
  while (k < len(s) - 1) & (a # 0) & (Machine.Get8(a + k) # 0) do
    s[k] := chr(short(Machine.Get8(a + k))); inc(k)
  end;
  s[k] := 0X
end Name;

(*@ purpose: Памяти нет: ловушка 7.
    modifies: io
    example: OutOfMemory -- Runtime error: out of memory
*)
procedure OutOfMemory*;
begin
  KTrap.Trap(7, 0, 0, 0)
end OutOfMemory;

end KMem.
