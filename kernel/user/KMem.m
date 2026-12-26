(*@ module: KMem
    kind: system
    purpose: Память процесса (docs/KERNEL.md, разделы 11 и 12): для его кучи KGc -- область
      [KUser.HeapLow, KUser.HeapHigh) пространства процесса (страницы в ней ядро даёт при
      первом обращении), для обменной кучи KXMem -- общая область, которую называет ядро
      (системный вызов Exchange). В ядре тот же интерфейс даёт kernel/KMem.m.
*)
module KMem;

import KTrap, Machine;

const
  Low = 48000000H;    (* KUser.HeapLow *)
  High = 78000000H;   (* KUser.HeapHigh *)
  Call = 4;           (* KSys.Exchange: 0 -- начало обменной кучи, 1 -- конец *)

var given: boolean;   (* область отдана *)

(*@ purpose: Отдать область кучи сборщику (один раз; потом -- пустая область).
    post 60: start <= lim
    modifies: given, start, lim
    example: Region(lo, hi) -- hi - lo = 768 МиБ
*)
procedure Region*(var start, lim: longint);
begin
  start := Low; lim := High;
  if given then lim := start end;
  given := true;
  assert(start <= lim, 60)
end Region;

(*@ purpose: Область обменной кучи [start, lim) -- у ядра (KSys.Exchange).
    post 60: start < lim
    modifies: start, lim
    example: Exchange(lo, hi) -- средняя треть памяти машины
*)
procedure Exchange*(var start, lim: longint);
begin
  start := Machine.Syscall(Call, 0, 0, 0, 0); lim := Machine.Syscall(Call, 1, 0, 0, 0);
  assert(start < lim, 60)
end Exchange;

(*@ purpose: Памяти нет: ловушка 7.
    modifies: io
    example: OutOfMemory -- Runtime error: out of memory
*)
procedure OutOfMemory*;
begin
  KTrap.Trap(7, 0, 0, 0)
end OutOfMemory;

end KMem.
