(*@ module: XHeapTest
    kind: test
    purpose: Обменная куча ядра kernel/KXHeap.m на Linux: объекты, вложенные владения,
      открытые массивы, длинный список; после dispose живых объектов нет, а память
      возвращается в кучу (объектов за всё время больше, чем помещается в арену).
*)
module XHeapTest;

import KGc, KXHeap, Out;

type
  Line = linear pointer to LineDesc;
  LineDesc = record len: integer; next: Line end;
  Bytes = linear pointer to array of char;
  Grid = linear pointer to array of array of Line;
  Box = linear pointer to BoxDesc;
  BoxDesc = record a: array 3 of Line; b: Bytes; g: Grid; n: integer end;

(*@ purpose: Список длин 1 .. n.
    modifies: -
*)
procedure Lines(n: integer): Line;
  var result, node: Line; i: integer;
begin
  result := nil;
  for i := n to 1 by -1 do
    new(node); node.len := i; node.next := result; result := node
  end;
  return result
end Lines;

(*@ purpose: Сумма длин списка l.
    modifies: -
*)
procedure Sum(var l: Line): integer;
  var result: integer;
begin
  result := 0;
  if l # nil then result := l.len + Sum(l.next) end;
  return result
end Sum;

(*@ purpose: Коробка со списками, строкой и сеткой списков; освобождается целиком.
    modifies: io
*)
procedure Boxes;
  var b: Box; i, j: integer;
begin
  new(b); b.a[0] := Lines(3); b.a[2] := Lines(5); new(b.b, 100); b.b[99] := "z";
  new(b.g, 4, 5);
  for i := 0 to 3 do for j := 0 to 4 do b.g[i, j] := Lines(i + j) end end;
  Out.Int(Sum(b.a[0]) + Sum(b.a[2]), 0); Out.Char(" "); Out.Int(Sum(b.g[3, 4]), 0);
  Out.Char(" "); Out.Char(b.b[99]); Out.Char(" "); Out.Int(short(KXHeap.Live()), 0); Out.Ln;
  dispose(b);
  Out.Int(short(KXHeap.Live()), 0); Out.Ln
end Boxes;

(*@ purpose: Много объектов по очереди: память освобождённых снова идёт в дело.
    modifies: io
*)
procedure Churn;
  var l: Line; k, s: integer;
begin
  s := 0;
  for k := 1 to 20000 do l := Lines(200); s := (s + Sum(l)) mod 1000; dispose(l) end;
  Out.Int(s, 0); Out.Char(" "); Out.Int(short(KXHeap.Live()), 0); Out.Ln
end Churn;

(*@ purpose: Длинный список: обход при освобождении -- цикл.
    modifies: io
*)
procedure Long;
  var l: Line;
begin
  l := Lines(1000000); Out.Int(l.len, 0); Out.Char(" ");
  Out.Int(short(KXHeap.Live()), 0); Out.Ln;
  dispose(l);
  Out.Int(short(KXHeap.Live()), 0); Out.Ln
end Long;

begin
  Boxes; Churn; Long;
  if KGc.Used() < 100000000 then Out.String("heap ok") else Out.String("heap big") end;
  Out.Ln
end XHeapTest.
