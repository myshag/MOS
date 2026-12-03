(*@ module: KMem
    kind: system
    purpose: Память для проверки сборщика kernel/KGc.m на Linux: вместо памяти машины --
      массив arena (docs/KERNEL.md, раздел 7).
*)
module KMem;

import Machine;

const Words = 16000000;   (* 128 МиБ *)

var
  arena: array Words of longint;
  given: boolean;

(*@ purpose: Отдать арену куче сборщика (один раз; потом -- пустая область).
    post 60: start <= lim
    modifies: given, start, lim
    example: Region(lo, hi) -- hi - lo = 128 МиБ
*)
procedure Region*(var start, lim: longint);
begin
  start := Machine.Adr(arena); lim := start + 8 * Words;
  if given then lim := start end;
  given := true;
  assert(start <= lim, 60)
end Region;

(*@ purpose: Памяти нет: ловушка (сама процедура -- нарушение предусловия: арена отдана, и
      больше памяти не бывает).
    pre 20: ~given
    modifies: io
    example: OutOfMemory -- Runtime error: assertion failed (20)
*)
procedure OutOfMemory*;
begin
  assert(~given, 20)
end OutOfMemory;

end KMem.
