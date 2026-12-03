(*@ module: KCopy
    kind: system
    purpose: memcpy, memmove и memset ядра (Y-2): их вызывает код, который LLVM выводит для
      копирования и обнуления записей и массивов.
    note: Сначала по 8 байтов, хвост -- по байту. Функции модуля system -- с "no-builtins"
      (Y-3), поэтому LLVM не заменяет эти циклы вызовом memcpy.
*)
module KCopy;

import Machine;

(*@ purpose: Скопировать n байтов с адреса src на адрес dst от начала к концу.
    modifies: память [dst, dst + n)
    example: Forward(d, s, 20): два слова по 8 байтов и 4 байта
*)
procedure Forward(dst, src, n: longint);
  var i: longint;
begin
  i := 0;
  (*@ invariant -: байты [0, i) скопированы, i кратно 8
      variant: n - i
  *)
  while i + 8 <= n do Machine.Put64(dst + i, Machine.Get64(src + i)); i := i + 8 end;
  (*@ invariant -: байты [0, i) скопированы
      variant: n - i
  *)
  while i < n do Machine.Put8(dst + i, Machine.Get8(src + i)); inc(i) end
end Forward;

(*@ purpose: Скопировать n байтов с адреса src на адрес dst от конца к началу.
    modifies: память [dst, dst + n)
    example: Backward(d, s, 20) при d > s
*)
procedure Backward(dst, src, n: longint);
  var i: longint;
begin
  i := n;
  (*@ invariant -: байты [i, n) скопированы
      variant: i
  *)
  while i >= 8 do i := i - 8; Machine.Put64(dst + i, Machine.Get64(src + i)) end;
  (*@ invariant -: байты [i, n) скопированы
      variant: i
  *)
  while i > 0 do dec(i); Machine.Put8(dst + i, Machine.Get8(src + i)) end
end Backward;

(*@ purpose: memcpy: области не пересекаются.
    symbol: memcpy
    modifies: память [dst, dst + n)
    example: Copy(d, s, 16) = d
*)
procedure Copy(dst, src, n: longint): longint;
  var result: longint;
begin
  Forward(dst, src, n); result := dst;
  return result
end Copy;

(*@ purpose: memmove: области могут пересекаться.
    symbol: memmove
    modifies: память [dst, dst + n)
    example: Move(d, s, 16) = d
*)
procedure Move(dst, src, n: longint): longint;
  var result: longint;
begin
  if (dst > src) & (dst < src + n) then Backward(dst, src, n) else Forward(dst, src, n) end;
  result := dst;
  return result
end Move;

(*@ purpose: memset: n байтов по адресу dst -- младший байт b.
    symbol: memset
    modifies: память [dst, dst + n)
    example: Fill(d, 0, 16) = d
*)
procedure Fill(dst: longint; b: integer; n: longint): longint;
  var result, i, w: longint;
begin
  w := b mod 256; w := w * 101H; w := w * 10001H; w := w * 100000001H;
  i := 0;
  (*@ invariant -: байты [0, i) заполнены, i кратно 8
      variant: n - i
  *)
  while i + 8 <= n do Machine.Put64(dst + i, w); i := i + 8 end;
  (*@ invariant -: байты [0, i) заполнены
      variant: n - i
  *)
  while i < n do Machine.Put8(dst + i, w); inc(i) end;
  result := dst;
  return result
end Fill;

end KCopy.
