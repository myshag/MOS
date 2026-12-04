(*@ module: KFrame
    kind: system
    purpose: Физические страницы по 4 КиБ для адресных пространств процессов (KVm): память
      даёт KMem.Pages при первом выделении, страница выдаётся обнулённой (Alloc) и
      возвращается (Free).
    note: Свободные страницы -- список через первое слово страницы; новые берутся от next.
      Ядро отображает первый 1 ГиБ само на себя, поэтому адрес страницы -- и физический, и
      адрес в ядре. На Linux (проверка VmTest) страницы -- из массива xtest/gc/KMem.m.
*)
module KFrame;

import KMem, Machine;

const
  Size* = 1000H;   (* размер страницы *)
  NoMemory = 7;    (* вид ловушки okc_trap: out of memory *)

var
  next, limit: longint;   (* ещё не выданная память [next, limit) *)
  free: longint;          (* список свободных страниц *)
  used: longint;          (* выдано страниц *)
  ready: boolean;         (* память получена *)

(*@ purpose: Получить память у KMem.Pages (края выравниваются до страницы внутрь).
    modifies: next, limit, ready
    example: Init в начале Alloc
*)
procedure Init;
  var start, lim: longint;
begin
  if ~ready then
    KMem.Pages(start, lim);
    next := (start + Size - 1) div Size * Size; limit := lim div Size * Size;
    if next > limit then next := limit end;
    ready := true
  end
end Init;

(*@ purpose: Новая обнулённая страница; памяти нет -- ловушка out of memory.
    post 60: (result > 0) & (result mod Size = 0)
    modifies: next, limit, ready, free, used, память страниц, io
    example: pt := Alloc() -- таблица страниц
*)
procedure Alloc*(): longint;
  var result: longint;
begin
  Init;
  if free # 0 then result := free; free := Machine.Get64(free)
  elsif next < limit then result := next; next := next + Size
  else result := 0; Machine.Trap(NoMemory, 0, 0, 0)
  end;
  Machine.Fill(result, Size, 0); inc(used);
  assert((result > 0) & (result mod Size = 0), 60);
  return result
end Alloc;

(*@ purpose: Вернуть страницу f.
    pre 20: (f > 0) & (f mod Size = 0) & (used > 0)
    modifies: free, used, память страниц
    example: Free(pt)
*)
procedure Free*(f: longint);
begin
  assert((f > 0) & (f mod Size = 0) & (used > 0), 20);
  Machine.Put64(f, free); free := f; dec(used)
end Free;

(*@ purpose: Число выданных страниц.
    post 60: result >= 0
    modifies: -
    example: Used() = 0 после Free всех страниц
*)
procedure Used*(): longint;
  var result: longint;
begin
  result := used;
  assert(result >= 0, 60);
  return result
end Used;

end KFrame.
