(*@ module: GcTest
    kind: main
    purpose: Точный сборщик kernel/KGc.m на Linux: списки, деревья, массивы указателей,
      открытые массивы, глобальные корни и указатели в кадрах переживают сборки, а мусор
      собирается: мусора больше арены (128 МиБ).
*)
module GcTest;

import KGc, Out;

type
  List = pointer to Node;
  Node = record v: integer; next: List end;
  Tree = pointer to Fork;
  Fork = record key: integer; left, right: Tree end;
  Many = array 8 of List;
  Pair = record tag: integer; list: List end;
  Pairs = array 3 of Pair;
  Box = pointer to Holder;
  Holder = record pad: integer; many: Many; pairs: Pairs end;
  Lists = pointer to array of List;
  Grid = pointer to array of array of Tree;

var keep: List; box: Box;

(*@ purpose: Список n, n - 1, ..., 1.
    pre 20: n >= 0
    modifies: -
    example: Make(3) -- 3, 2, 1
*)
procedure Make(n: integer): List;
  var result, q: List; i: integer;
begin
  assert(n >= 0, 20);
  result := nil;
  for i := 1 to n do new(q); q.v := i; q.next := result; result := q end;
  return result
end Make;

(*@ purpose: Сумма значений списка.
    modifies: -
    example: Sum(Make(3)) = 6
*)
procedure Sum(p: List): integer;
  var result: integer;
begin
  result := 0;
  (*@ invariant -: result -- сумма пройденных узлов
      variant: -
  *)
  while p # nil do result := result + p.v; p := p.next end;
  return result
end Sum;

(*@ purpose: Полное дерево глубины d с ключами от k.
    pre 20: d >= 0
    variant: d
    modifies: -
    example: Build(2, 1) -- три узла
*)
procedure Build(d, k: integer): Tree;
  var result: Tree;
begin
  assert(d >= 0, 20);
  result := nil;
  if d > 0 then
    new(result); result.key := k;
    result.left := Build(d - 1, 2 * k); result.right := Build(d - 1, 2 * k + 1)
  end;
  return result
end Build;

(*@ purpose: Сумма ключей дерева.
    variant: -
    modifies: -
    example: Keys(Build(2, 1)) = 6
*)
procedure Keys(t: Tree): integer;
  var result: integer;
begin
  result := 0;
  if t # nil then result := t.key + Keys(t.left) + Keys(t.right) end;
  return result
end Keys;

(*@ purpose: Много мусора: n списков по 100 узлов, которые сразу теряются.
    pre 20: n >= 0
    modifies: -
    example: Churn(1000)
*)
procedure Churn(n: integer);
  var i, s: integer; l: List;
begin
  assert(n >= 0, 20);
  s := 0;
  for i := 1 to n do l := Make(100); s := s + Sum(l) mod 7 end;
  if s < 0 then Out.String("?") end
end Churn;

(*@ purpose: Сумма сумм открытого массива списков (параметр-значение -- копия в стеке).
    modifies: -
    example: Total(a) после Fill
*)
procedure Total(a: array of List): integer;
  var result, i: integer;
begin
  result := 0; Churn(200);
  for i := 0 to len(a) - 1 do result := result + Sum(a[i]) end;
  return result
end Total;

(*@ purpose: Проверка: дерево в локальной переменной и указатели в записях и массивах
      переживают сборки посреди работы.
    modifies: keep, box, io
    example: tree 32767 / box 360 600 / lists 55 55 / grid 3
*)
procedure Run;
  var t: Tree; ls: Lists; gr: Grid; i, j: integer;
begin
  t := Build(14, 1); keep := Make(10);
  new(box); box.pad := 1;
  for i := 0 to 7 do box.many[i] := Make(i + 5) end;
  for i := 0 to 2 do box.pairs[i].list := Make(4 * (i + 1)) end;
  Churn(3000); KGc.Collect;
  j := 0; for i := 0 to 7 do j := j + Sum(box.many[i]) end;
  Out.String("tree "); Out.Int(Keys(t) mod 100000, 0); Out.Ln;
  Out.String("box "); Out.Int(j, 0); Out.Char(" ");
  Out.Int(Sum(box.pairs[0].list) + Sum(box.pairs[1].list) * 10 + Sum(box.pairs[2].list), 0);
  Out.Ln;
  new(ls, 10); for i := 0 to 9 do ls[i] := Make(i + 1) end;
  Churn(2000);
  j := 0; for i := 0 to 9 do j := j + Sum(ls[i]) mod 10 end;
  Out.String("lists "); Out.Int(Total(ls^) - 165, 0); Out.Char(" "); Out.Int(j, 0); Out.Ln;
  new(gr, 3, 4); gr[2, 3] := Build(2, 1); Churn(2000);
  Out.String("grid "); Out.Int(Keys(gr[2, 3]) div 2, 0); Out.Ln
end Run;

begin
  Run; Churn(60000); KGc.Collect;
  Out.String("keep "); Out.Int(Sum(keep), 0); Out.Ln;
  if KGc.Count() >= 3 then Out.String("collections ok") else Out.String("few collections") end;
  Out.Ln;
  box := nil; KGc.Collect;
  if KGc.Live() < 100000 then Out.String("live small") else Out.String("live big") end;
  Out.Ln
end GcTest.
