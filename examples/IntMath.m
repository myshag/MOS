(*@ module: IntMath
    kind: lib
    purpose: Целочисленная арифметика с явным контролем диапазона.
*)
MODULE IntMath;

(*@ purpose: Проверить, что x представимо типом INTEGER.
    post 60: result = ((x >= MIN(INTEGER)) & (x <= MAX(INTEGER)))
    modifies: -
    example: FitsInt(0) = TRUE
    example: FitsInt(MAX(INTEGER) + 1) = FALSE
*)
PROCEDURE FitsInt*(x: LONGINT): BOOLEAN;
  VAR result: BOOLEAN;
BEGIN
  result := (x >= MIN(INTEGER)) & (x <= MAX(INTEGER));
  ASSERT(result = ((x >= MIN(INTEGER)) & (x <= MAX(INTEGER))), 60);
  RETURN result
END FitsInt;

(*@ purpose: Наибольший общий делитель двух неотрицательных чисел.
    pre 20: a >= 0
    pre 21: b >= 0
    pre 22: (a # 0) OR (b # 0)
    post 60: result > 0
    post 61: (a MOD result = 0) & (b MOD result = 0)
    post -: никакое d > result не делит a и b одновременно
    modifies: -
    example: Gcd(12, 18) = 6
    example: Gcd(0, 5) = 5
*)
PROCEDURE Gcd*(a, b: INTEGER): INTEGER;
  VAR x, y, t, result: INTEGER;
BEGIN
  ASSERT(a >= 0, 20);
  ASSERT(b >= 0, 21);
  ASSERT((a # 0) OR (b # 0), 22);
  x := a; y := b;
  (*@ invariant -: НОД(x, y) = НОД(a, b); x >= 0; y >= 0
      variant: y
  *)
  WHILE y # 0 DO
    t := x MOD y; x := y; y := t
  END;
  result := x;
  ASSERT(result > 0, 60);
  ASSERT((a MOD result = 0) & (b MOD result = 0), 61);
  RETURN result
END Gcd;

END IntMath.
