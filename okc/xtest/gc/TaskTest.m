(*@ module: TaskTest
    kind: main
    purpose: Задачи ядра kernel/KTask.m на Linux (Machine.Switch, Machine.Call, свои теневые
      стеки): задачи с аргументами, порядок запуска, сборки посреди задач (список главной
      задачи виден сборщику только через таблицу KTask), места и стеки задач используются
      снова.
*)
module TaskTest;

import KGc, KTask, Out;

const
  Workers = 8;
  Rounds = 3;
  Batch = 60;

type
  List = pointer to Node;
  Node = record v: integer; next: List end;

var
  sums: array Workers of integer;
  order: array Workers of integer;
  started, done: integer;

(*@ purpose: Список чисел 1 .. n.
    pre 20: n >= 0
    modifies: память кучи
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

(*@ purpose: Сумма чисел списка l.
    modifies: -
    example: Sum(Make(3)) = 6
*)
procedure Sum(l: List): integer;
  var result: integer;
begin
  result := 0;
  (*@ invariant -: result -- сумма просмотренной части
      variant: длина l
  *)
  while l # nil do result := result + l.v; l := l.next end;
  return result
end Sum;

(*@ purpose: Задача k: свой список из n чисел и мусор (сборки посреди задачи), затем сумма.
    pre 20: (k >= 0) & (k < Workers) & (n >= 0)
    modifies: sums, order, started, память кучи
    example: spawn Worker(2, 1002)
*)
procedure Worker(k, n: integer);
  var l, q: List; i: integer;
begin
  assert((k >= 0) & (k < Workers) & (n >= 0), 20);
  order[started] := k; inc(started);
  l := Make(n);
  for i := 1 to 300000 do new(q); q.v := i end;
  sums[k] := Sum(l)
end Worker;

(*@ purpose: Короткая задача: отметить, что выполнилась.
    modifies: done
    example: spawn Tick()
*)
procedure Tick;
begin
  inc(done)
end Tick;

(*@ purpose: Главная задача держит свой список в кадре, пока задачи выделяют память.
    modifies: sums, order, started, done, память кучи, io
    example: Main
*)
procedure Main;
  var mine: List; k, r, before: integer;
begin
  mine := Make(1000); started := 0; before := short(KGc.Count());
  for k := 0 to Workers - 1 do spawn Worker(k, 1000 + k) end;
  Out.String("spawned "); Out.Int(KTask.Live(), 0); Out.String(" started ");
  Out.Int(started, 0); Out.Ln;
  KTask.Join;
  for k := 0 to Workers - 1 do Out.Int(order[k], 2) end;
  Out.Ln;
  for k := 0 to Workers - 1 do Out.Int(sums[k], 0); Out.Char(" ") end;
  Out.Ln;
  Out.String("mine "); Out.Int(Sum(mine), 0); Out.Ln;
  if KGc.Count() - before >= 2 then Out.String("collections ok") else Out.String("few") end;
  Out.Ln;
  done := 0;
  for r := 1 to Rounds do
    for k := 1 to Batch do spawn Tick() end;
    KTask.Join
  end;
  Out.String("ticks "); Out.Int(done, 0); Out.String(" live "); Out.Int(KTask.Live(), 0);
  Out.Ln
end Main;

begin
  Main
end TaskTest.
