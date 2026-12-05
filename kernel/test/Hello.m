(*@ module: Hello
    kind: main
    purpose: Первая программа ядра: вывод в COM1, куча, копирование массивов.
*)
module Hello;

import Out;

type
  Node = pointer to NodeDesc;
  NodeDesc = record v: integer; name: array 40 of char; next: Node end;

var list, p: Node; i, k, sum: integer; a, b: array 300 of integer;

begin
  Out.String("Hello from MOS"); Out.Ln;
  list := nil;
  for i := 1 to 1000 do new(p); p.v := i; p.name := "node"; p.next := list; list := p end;
  sum := 0; p := list; k := 0;
  (*@ invariant -: sum -- сумма v первых k узлов, p -- узел k
      variant: 1000 - k
  *)
  while p # nil do sum := sum + p.v; p := p.next; inc(k) end;
  Out.String("sum "); Out.Int(sum, 0); Out.Ln;
  for i := 0 to 299 do a[i] := i * i end;
  b := a;
  Out.String("copy "); Out.Int(b[299], 8); Out.LongInt(-9223372036854775807 - 1, 0); Out.Ln
end Hello.
