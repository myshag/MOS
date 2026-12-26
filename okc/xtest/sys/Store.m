(*@ module: Store
    kind: service
    purpose: Хранилище пар ключ-значение -- сервис в своём процессе (PROCESSES.md, раздел 6):
      клиент вызывает его процедуры через заглушку.
    invariant 100: Valid
*)
module Store;

const
  Max = 4;
  KeyLen* = 16;
  ok* = 0; errMissing* = 1; errFull* = 2; errUnavailable* = 9;

type
  Key* = array KeyLen of char;

var
  keys: array Max of Key;
  vals: array Max of integer;
  n: integer;

(*@ purpose: Инвариант: число пар в пределах.
    modifies: -
*)
procedure Valid(): boolean;
begin
  return (n >= 0) & (n <= Max)
end Valid;

(*@ purpose: Номер пары с ключом key или -1.
    pre 20: Valid()
    post 60: (result >= -1) & (result < n)
    modifies: -
    example: Find("a") после Put("a", ...) -- номер этой пары
*)
procedure Find(key: Key): integer;
  var result, i: integer;
begin
  assert(Valid(), 20);
  result := -1;
  for i := 0 to n - 1 do
    if keys[i] = key then result := i end
  end;
  assert((result >= -1) & (result < n), 60);
  return result
end Find;

(*@ purpose: Запомнить value под ключом key.
    pre 20: Valid()
    pre 21: value >= 0
    modifies: keys, vals, n, err
    example: Put("a", 1, err) -- err = ok
*)
procedure Put*(key: Key; value: integer; var err: integer);
  var i: integer;
begin
  assert(Valid(), 20);
  assert(value >= 0, 21);
  i := Find(key); err := ok;
  if i >= 0 then vals[i] := value
  elsif n < Max then keys[n] := key; vals[n] := value; inc(n)
  else err := errFull
  end;
  assert(Valid(), 100)
end Put;

(*@ purpose: Значение по ключу key.
    pre 20: Valid()
    modifies: value, err
    example: Get("a", v, err) после Put("a", 1, err) -- v = 1
*)
procedure Get*(key: Key; var value: integer; var err: integer);
  var i: integer;
begin
  assert(Valid(), 20);
  i := Find(key);
  if i >= 0 then value := vals[i]; err := ok else err := errMissing end;
  assert(Valid(), 100)
end Get;

(*@ purpose: Число пар.
    pre 20: Valid()
    post 60: result = n
    modifies: err
    example: Count(err) в начале -- 0
*)
procedure Count*(var err: integer): integer;
  var result: integer;
begin
  assert(Valid(), 20);
  result := n; err := ok;
  assert(result = n, 60);
  assert(Valid(), 100);
  return result
end Count;

(*@ purpose: Частное 100 div x (x = 0 -- ловушка в процессе сервиса).
    pre 20: Valid()
    modifies: q, err
    example: Div(7, q, err) -- q = 14
*)
procedure Div*(x: integer; var q: integer; var err: integer);
begin
  assert(Valid(), 20);
  q := 100 div x; err := ok;
  assert(Valid(), 100)
end Div;

begin
  n := 0
end Store.
