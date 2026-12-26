(*@ module: KCopy
    kind: system
    purpose: memcpy, memmove и memset на Обероне-К (Y-2): их вызывает код, который выводит
      LLVM для копирования и обнуления, -- и в этой программе на Linux тоже (docs/KERNEL.md).
    note: Циклы по байтам; LLVM не заменяет их вызовом memcpy внутри самой memcpy, так как у
      функций модуля system атрибут "no-builtins" (Y-3). calls -- число вызовов.
*)
module KCopy;

import Machine;

var calls: longint;

(*@ purpose: Скопировать n байтов с адреса src на адрес dst, вперёд или назад.
    modifies: память [dst, dst + n)
    example: Move(d, s, 4, true) -- как memmove при dst > src
*)
procedure Move(dst, src, n: longint; back: boolean);
  var i: longint;
begin
  inc(calls);
  if back then
    i := n;
    (*@ invariant -: байты [i, n) скопированы
        variant: i
    *)
    while i > 0 do dec(i); Machine.Put8(dst + i, Machine.Get8(src + i)) end
  else
    i := 0;
    (*@ invariant -: байты [0, i) скопированы
        variant: n - i
    *)
    while i < n do Machine.Put8(dst + i, Machine.Get8(src + i)); inc(i) end
  end
end Move;

(*@ purpose: memcpy: области не пересекаются.
    symbol: memcpy
    modifies: память [dst, dst + n)
    example: Copy(d, s, 16) = d
*)
procedure Copy(dst, src, n: longint): longint;
  var result: longint;
begin
  Move(dst, src, n, false); result := dst;
  return result
end Copy;

(*@ purpose: memmove: области могут пересекаться.
    symbol: memmove
    modifies: память [dst, dst + n)
    example: Shift(d, s, 16) = d
*)
procedure Shift(dst, src, n: longint): longint;
  var result: longint;
begin
  Move(dst, src, n, (dst > src) & (dst < src + n)); result := dst;
  return result
end Shift;

(*@ purpose: memset: n байтов по адресу dst -- значение b.
    symbol: memset
    modifies: память [dst, dst + n)
    example: Fill(d, 0, 16) = d
*)
procedure Fill(dst: longint; b: integer; n: longint): longint;
  var result, i: longint;
begin
  inc(calls); i := 0;
  (*@ invariant -: байты [0, i) заполнены
      variant: n - i
  *)
  while i < n do Machine.Put8(dst + i, b); inc(i) end;
  result := dst;
  return result
end Fill;

(*@ purpose: Число вызовов memcpy, memmove и memset этого модуля.
    modifies: -
    example: Calls() > 0 после копирования большого массива
*)
procedure Calls*(): longint;
  var result: longint;
begin
  result := calls;
  return result
end Calls;

end KCopy.
