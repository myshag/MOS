(*@ module: Counter
    kind: service
    purpose: Счётчик -- сервис, который заменяют новой версией на ходу (PROCESSES.md,
      раздел 7.2, D-5): версия 1; версия 2 -- xtest/sys/v2/Counter.m.
    invariant 100: Valid
*)
module Counter;

const
  ok* = 0; errUnavailable* = 9;
  Release = 1;

var
  total, calls: integer;

(*@ purpose: Инвариант: сумма и число вызовов неотрицательны.
    modifies: -
*)
procedure Valid(): boolean;
begin
  return (total >= 0) & (calls >= 0)
end Valid;

(*@ purpose: Прибавить x к сумме.
    pre 20: Valid()
    pre 21: x >= 0
    modifies: total, calls, err
    example: Add(2, err) -- сумма больше на 2
*)
procedure Add*(x: integer; var err: integer);
begin
  assert(Valid(), 20);
  assert(x >= 0, 21);
  total := total + x; inc(calls); err := ok;
  assert(Valid(), 100)
end Add;

(*@ purpose: Сумма всех прибавленных чисел.
    pre 20: Valid()
    post 60: result = total
    modifies: err
    example: Total(err) после Add(2, err) в начале -- 2
*)
procedure Total*(var err: integer): integer;
  var result: integer;
begin
  assert(Valid(), 20);
  result := total; err := ok;
  assert(result = total, 60);
  assert(Valid(), 100);
  return result
end Total;

(*@ purpose: Номер версии сервиса.
    pre 20: Valid()
    post 60: result = Release
    modifies: err
    example: Version(err) -- 1
*)
procedure Version*(var err: integer): integer;
  var result: integer;
begin
  assert(Valid(), 20);
  result := Release; err := ok;
  assert(result = Release, 60);
  assert(Valid(), 100);
  return result
end Version;

begin
  total := 0; calls := 0
end Counter.
