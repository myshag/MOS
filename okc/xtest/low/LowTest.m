(*@ module: LowTest
    kind: test
    purpose: Модули вида system на Linux (docs/KERNEL.md, шаг 1): Machine и функции memcpy,
      memmove, memset, которые даёт KCopy через клаузу symbol.
*)
module LowTest;

import KCopy, LowMem, Out;

type Big = array 1000 of integer;

var x, y: Big;

(*@ purpose: Копия большого массива идёт через memcpy, а обнуление -- через memset KCopy.
    modifies: x, y, io
    example: copy 999 ok
*)
procedure Copies;
  var i: integer; c: longint;
begin
  for i := 0 to 999 do x[i] := i end;
  c := KCopy.Calls();
  y := x;
  Out.String("copy "); Out.Int(y[999], 0);
  if KCopy.Calls() > c then Out.String(" ok") else Out.String(" inline") end;
  Out.Ln
end Copies;

begin
  LowMem.Access; LowMem.Bytes; LowMem.Clock; LowMem.Calls; Copies
end LowTest.
