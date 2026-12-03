(*@ module: LinearTest
    kind: test
    purpose: Обменная куча: создание, перенос, освобождение (PROCESSES.md, раздел 3).
*)
module LinearTest;

import Out;

type
  Line = linear pointer to LineDesc;
  LineDesc = record len: integer; next: Line end;
  Bytes = linear pointer to array of char;
  Box = linear pointer to BoxDesc;
  BoxDesc = record a: array 3 of Line; b: Bytes; n: integer end;

var
  g: Line;
  total: integer;

(*@ purpose: Список строк 1 .. n.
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

(*@ purpose: Сумма длин списка l (обход через var-параметр).
    modifies: -
*)
procedure Sum(var l: Line): integer;
  var result: integer;
begin
  result := 0;
  if l # nil then result := l.len + Sum(l.next) end;
  return result
end Sum;

(*@ purpose: Учесть и освободить список l.
    modifies: total
*)
procedure Consume(l: Line);
begin
  total := total + Sum(l); dispose(l)
end Consume;

(*@ purpose: Длинный список: освобождение -- цикл, а не рекурсия.
    modifies: -
*)
procedure Long;
  var l: Line;
begin
  l := Lines(1000000); Out.Int(l.len, 0); Out.Ln; dispose(l)
end Long;

(*@ purpose: Перенос между переменными, полями и элементами.
    modifies: io
*)
procedure Moves;
  var p, q: Line; b: Box;
begin
  new(p); p.len := 7; q := p;
  if p = nil then Out.String("p moved") end; Out.Ln;
  new(b); b.a[1] := q; b.n := 3;
  if q = nil then Out.String("q moved") end; Out.Ln;
  new(b.b, 10); b.b[0] := "x"; Out.Char(b.b[0]); Out.Int(len(b.b^), 3); Out.Ln;
  p := b.a[1]; Out.Int(p.len, 0);
  if b.a[1] = nil then Out.String(" slot emptied") end; Out.Ln;
  b.a[2] := p; b.a[0] := Lines(4);
  Out.Int(Sum(b.a[0]), 0); Out.Ln;
  dispose(b); dispose(q);
  if b = nil then Out.String("disposed") end; Out.Ln
end Moves;

begin
  total := 0;
  Consume(Lines(10)); g := Lines(3); Consume(g); Out.Int(total, 0); Out.Ln;
  if g = nil then Out.String("g moved") end; Out.Ln;
  new(g); dispose(g); dispose(g);
  Long; Moves
end LinearTest.
