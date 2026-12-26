(*@ module: IntMath
    kind: lib
    purpose: Целочисленная арифметика с явным контролем диапазона.
*)
module IntMath;

(*@ purpose: Проверить, что x представимо типом integer.
    post 60: result = ((x >= min(integer)) & (x <= max(integer)))
    modifies: -
    example: FitsInt(0) = true
    example: FitsInt(max(integer) + 1) = false
*)
procedure FitsInt*(x: longint): boolean;
  var result: boolean;
begin
  result := (x >= min(integer)) & (x <= max(integer));
  assert(result = ((x >= min(integer)) & (x <= max(integer))), 60);
  return result
end FitsInt;

(*@ purpose: Наибольший общий делитель двух неотрицательных чисел.
    pre 20: a >= 0
    pre 21: b >= 0
    pre 22: (a # 0) or (b # 0)
    post 60: result > 0
    post 61: (a mod result = 0) & (b mod result = 0)
    post -: никакое d > result не делит a и b одновременно
    modifies: -
    example: Gcd(12, 18) = 6
    example: Gcd(0, 5) = 5
*)
procedure Gcd*(a, b: integer): integer;
  var x, y, t, result: integer;
begin
  assert(a >= 0, 20);
  assert(b >= 0, 21);
  assert((a # 0) or (b # 0), 22);
  x := a; y := b;
  (*@ invariant -: НОД(x, y) = НОД(a, b); x >= 0; y >= 0
      variant: y
  *)
  while y # 0 do
    t := x mod y; x := y; y := t
  end;
  result := x;
  assert(result > 0, 60);
  assert((a mod result = 0) & (b mod result = 0), 61);
  return result
end Gcd;

end IntMath.
