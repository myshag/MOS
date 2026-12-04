(*@ module: Heap
    kind: main
    purpose: Куча процесса: страницы по требованию -- 64 МиБ массивов в списке переживают
      сборки, затем halt(3): код процесса -- код машины (docs/KERNEL.md, раздел 11).
*)
module Heap;

import Out;

const Blocks = 1024;

type
  Block = pointer to Node;
  Node = record data: array 8192 of longint; next: Block end;

var
  list, b: Block;
  i, k: integer;
  sum: longint;

begin
  list := nil;
  for i := 1 to Blocks do new(b); b.data[0] := i; b.data[8191] := i; b.next := list; list := b end;
  for k := 1 to 3 do
    for i := 1 to Blocks do new(b); b.data[0] := -i end
  end;
  sum := 0; b := list;
  (*@ invariant -: sum -- сумма просмотренных блоков
      variant: длина b
  *)
  while b # nil do sum := sum + b.data[0] + b.data[8191]; b := b.next end;
  Out.String("sum "); Out.LongInt(sum, 0); Out.Ln;
  halt(3)
end Heap.
