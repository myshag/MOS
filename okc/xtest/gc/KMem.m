(*@ module: KMem
    kind: system
    purpose: Память для проверки сборщика kernel/KGc.m, страниц kernel/KFrame.m и обменной
      кучи kernel/KXMem.m на Linux: вместо памяти машины -- массивы arena, pages и exchange
      (docs/KERNEL.md, разделы 7, 11 и 12).
*)
module KMem;

import Machine;

const
  Words = 16000000;     (* 128 МиБ *)
  PageWords = 512 * 301;  (* 300 страниц по 4 КиБ и место для выравнивания *)
  XWords = 16000000;    (* обменная куча: 128 МиБ *)

var
  arena: array Words of longint;
  pages: array PageWords of longint;
  exchange: array XWords of longint;
  given, paged: boolean;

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

(*@ purpose: Отдать массив pages страницам KFrame (один раз; потом -- пустая область).
    post 60: start <= lim
    modifies: paged, start, lim
    example: Pages(lo, hi) -- hi - lo = 301 * 4 КиБ
*)
procedure Pages*(var start, lim: longint);
begin
  start := Machine.Adr(pages); lim := start + 8 * PageWords;
  if paged then lim := start end;
  paged := true;
  assert(start <= lim, 60)
end Pages;

(*@ purpose: Массив exchange -- область обменной кучи KXMem (всегда одна и та же).
    post 60: start < lim
    modifies: start, lim
    example: Exchange(lo, hi) -- hi - lo = 128 МиБ
*)
procedure Exchange*(var start, lim: longint);
begin
  start := Machine.Adr(exchange); lim := start + 8 * XWords;
  assert(start < lim, 60)
end Exchange;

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
