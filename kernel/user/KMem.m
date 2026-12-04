(*@ module: KMem
    kind: system
    purpose: Память процесса для его кучи KGc (docs/KERNEL.md, раздел 11): область
      [KUser.HeapLow, KUser.HeapHigh) пространства процесса; страницы в ней ядро даёт при
      первом обращении. В ядре тот же интерфейс даёт kernel/KMem.m.
*)
module KMem;

import KTrap;

const
  Low = 48000000H;    (* KUser.HeapLow *)
  High = 78000000H;   (* KUser.HeapHigh *)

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

(*@ purpose: Памяти нет: ловушка 7.
    modifies: io
    example: OutOfMemory -- Runtime error: out of memory
*)
procedure OutOfMemory*;
begin
  KTrap.Trap(7, 0, 0, 0)
end OutOfMemory;

end KMem.
