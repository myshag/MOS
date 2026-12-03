(*@ module: Trap
    kind: main
    purpose: Ловушка в ядре: сообщение в COM2 тем же текстом, что на Linux, и код 2.
*)
module Trap;

import Out;

var a: array 4 of integer; i: integer;

begin
  Out.String("before"); Out.Ln;
  i := 4;
  a[i mod 5] := 1;
  Out.String("after"); Out.Ln
end Trap.
