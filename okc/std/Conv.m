(*@ module: Conv
    kind: lib
    purpose: Перевод между текстом и числами: целые и вещественные из десятичной записи, целое в
      текст.
    note: Поведение совпадает с obc (atoi, atoll, atof, snprintf библиотеки C): начальные
      пробелы пропускаются, разбор останавливается на первом неподходящем знаке, текст без цифр
      даёт 0, целое вне диапазона longint -- наибольшее или наименьшее значение, IntVal --
      младшие 32 разряда. Вещественная запись (цифры, точка, порядок e или E) переводится с
      правильным округлением к ближайшему (к чётному при равенстве): число D * 10^e10 делится
      точно на больших целых. Шестнадцатеричная запись, inf и nan не поддерживаются.
*)
module Conv;

const
  Base = 32768;               (* основание разрядов больших целых, 2^15 *)
  BaseBits = 15;
  MaxLimbs = 300;             (* разрядов: хватает на 10^1150 со сдвигом *)
  MaxDigits = 800;            (* значащих цифр; больше 767 -- достаточно для округления *)
  MaxExp = 100000;            (* предел порядка записи *)
  LongLim = 922337203685477580;   (* max(longint) div 10 *)
  Two31 = 2147483648;
  Two32 = 4294967296;
  Two52 = 4503599627370496;
  Two53 = 9007199254740992;

type
  (* число d[0] + d[1] * Base + ... + d[n - 1] * Base^(n - 1), d[n - 1] # 0 *)
  Big = record
    n: integer;
    d: array MaxLimbs of integer
  end;
  (* разобранная запись: значение D * 10^e10, D -- первые MaxDigits значащих цифр *)
  Decimal = record
    neg: boolean;             (* знак минус *)
    seen: boolean;            (* была хотя бы одна цифра *)
    sticky: boolean;          (* среди отброшенных цифр есть не 0 *)
    nd: integer;              (* число значащих цифр в D *)
    e10: integer;
    num: Big                  (* D *)
  end;

(*@ purpose: Знак i строки s или 0X за её концом.
    modifies: -
    example: At("ab", 5) = 0X
*)
procedure At(s: array of char; i: integer): char;
  var result: char;
begin
  result := 0X;
  if (i >= 0) & (i < len(s)) then result := s[i] end;
  return result
end At;

(*@ purpose: c -- десятичная цифра.
    modifies: -
    example: IsDigit("7") = true
*)
procedure IsDigit(c: char): boolean;
begin
  return (c >= "0") & (c <= "9")
end IsDigit;

(*@ purpose: Пропустить пробельные знаки (пробел, 9X .. 0DX) с позиции i и знак числа; neg --
      был минус.
    modifies: i, neg
    example: в "  -5" i станет 3, neg = true
*)
procedure Lead(s: array of char; var i: integer; var neg: boolean);
begin
  (*@ invariant -: s[.. i - 1] -- пробельные знаки
      variant: len(s) - i
  *)
  while (At(s, i) = " ") or (At(s, i) >= 9X) & (At(s, i) <= 0DX) do inc(i) end;
  neg := At(s, i) = "-";
  if neg or (At(s, i) = "+") then inc(i) end
end Lead;

(*@ purpose: Целое из записи s (как atoll): вне диапазона -- max(longint) или min(longint).
    modifies: -
    example: LongIntVal(" -12x") = -12
*)
procedure LongIntVal*(s: array of char): longint;
  var result, acc: longint; i, d: integer; neg, over: boolean;
begin
  i := 0; Lead(s, i, neg);
  acc := 0; over := false;
  (*@ invariant -: -acc -- значение цифр s[..i - 1], если не over
      variant: len(s) - i
  *)
  while IsDigit(At(s, i)) do
    d := ord(At(s, i)) - ord("0");
    if (acc < -LongLim) or (acc = -LongLim) & (d > 8) then over := true
    else acc := acc * 10 - d
    end;
    inc(i)
  end;
  if over & neg then result := min(longint)
  elsif over or ~neg & (acc = min(longint)) then result := max(longint)
  elsif neg then result := acc
  else result := -acc
  end;
  return result
end LongIntVal;

(*@ purpose: Целое из записи s (как atoi): младшие 32 разряда значения LongIntVal(s).
    modifies: -
    example: IntVal("4294967297") = 1
*)
procedure IntVal*(s: array of char): integer;
  var result: integer; v: longint;
begin
  v := LongIntVal(s) mod Two32;
  if v >= Two31 then v := v - Two32 end;
  result := short(v);
  return result
end IntVal;

(*@ purpose: Записать n десятичной записью в s (как snprintf): не помещающиеся знаки
      отбрасываются, 0X пишется, если len(s) > 0.
    modifies: s
    example: ConvInt(-42, s) -- s = "-42"
*)
procedure ConvInt*(n: integer; var s: array of char);
  var v: longint; k, i: integer; buf: array 12 of char;
begin
  v := abs(long(n)); k := 0;
  (*@ invariant -: buf[0 .. k - 1] -- младшие цифры n в обратном порядке
      variant: v
  *)
  repeat
    buf[k] := chr(ord("0") + short(v mod 10)); v := v div 10; inc(k)
  until v = 0;
  if n < 0 then buf[k] := "-"; inc(k) end;
  i := 0;
  (*@ invariant -: s[0 .. i - 1] -- первые i знаков записи
      variant: k - i
  *)
  while (i < k) & (i < len(s) - 1) do s[i] := buf[k - 1 - i]; inc(i) end;
  if len(s) > 0 then s[i] := 0X end
end ConvInt;

(*@ purpose: a := a * m + c.
    pre 20: (m > 0) & (m <= Base) & (c >= 0) & (c < Base)
    modifies: a
    example: a = 5; MulAdd(a, 10, 3) -- a = 53
*)
procedure MulAdd(var a: Big; m, c: integer);
  var i, t: integer;
begin
  assert((m > 0) & (m <= Base) & (c >= 0) & (c < Base), 20);
  (*@ invariant -: a.d[0 .. i - 1] умножены, c -- перенос
      variant: a.n - i
  *)
  for i := 0 to a.n - 1 do
    t := a.d[i] * m + c; a.d[i] := t mod Base; c := t div Base
  end;
  (*@ invariant -: перенос c ещё не записан
      variant: c
  *)
  while c > 0 do a.d[a.n] := c mod Base; c := c div Base; inc(a.n) end
end MulAdd;

(*@ purpose: a := a * 10^k.
    pre 20: k >= 0
    modifies: a
    example: a = 3; Pow10(a, 2) -- a = 300
*)
procedure Pow10(var a: Big; k: integer);
begin
  assert(k >= 0, 20);
  (*@ invariant -: осталось умножить на 10^k
      variant: k
  *)
  while k >= 4 do MulAdd(a, 10000, 0); k := k - 4 end;
  (*@ invariant -: осталось умножить на 10^k
      variant: k
  *)
  while k > 0 do MulAdd(a, 10, 0); dec(k) end
end Pow10;

(*@ purpose: a := a * 2^k.
    pre 20: k >= 0
    modifies: a
    example: a = 3; Shl(a, 20) -- a = 3145728
*)
procedure Shl(var a: Big; k: integer);
  var whole, i: integer;
begin
  assert(k >= 0, 20);
  MulAdd(a, ash(1, k mod BaseBits), 0);
  whole := k div BaseBits;
  if (whole > 0) & (a.n > 0) then
    (*@ invariant -: a.d[i + 1 .. a.n - 1] сдвинуты на whole разрядов
        variant: i + 1
    *)
    for i := a.n - 1 to 0 by -1 do a.d[i + whole] := a.d[i] end;
    (*@ invariant -: a.d[0 .. i - 1] = 0
        variant: whole - i
    *)
    for i := 0 to whole - 1 do a.d[i] := 0 end;
    a.n := a.n + whole
  end
end Shl;

(*@ purpose: Число двоичных разрядов a (0 для нуля).
    post 60: result >= 0
    modifies: -
    example: Bits(a) = 3 при a = 5
*)
procedure Bits(var a: Big): integer;
  var result, top: integer;
begin
  result := 0;
  if a.n > 0 then
    result := (a.n - 1) * BaseBits; top := a.d[a.n - 1];
    (*@ invariant -: учтены разряды top, уже сдвинутые
        variant: top
    *)
    while top > 0 do inc(result); top := top div 2 end
  end;
  assert(result >= 0, 60);
  return result
end Bits;

(*@ purpose: Сравнение a и b: -1, 0 или 1.
    modifies: -
    example: Cmp(a, a) = 0
*)
procedure Cmp(var a, b: Big): integer;
  var result, i: integer;
begin
  if a.n # b.n then result := a.n - b.n
  else
    result := 0; i := a.n - 1;
    (*@ invariant -: a.d[i + 1 ..] = b.d[i + 1 ..] или result # 0
        variant: i + 1
    *)
    while (result = 0) & (i >= 0) do result := a.d[i] - b.d[i]; dec(i) end
  end;
  if result > 0 then result := 1 elsif result < 0 then result := -1 end;
  return result
end Cmp;

(*@ purpose: a := a - b.
    pre 20: Cmp(a, b) >= 0
    modifies: a
    example: a = 10, b = 3; Sub(a, b) -- a = 7
*)
procedure Sub(var a, b: Big);
  var i, borrow, t: integer;
begin
  assert(Cmp(a, b) >= 0, 20);
  borrow := 0;
  (*@ invariant -: a.d[0 .. i - 1] вычтены, borrow -- заём
      variant: a.n - i
  *)
  for i := 0 to a.n - 1 do
    t := a.d[i] - borrow;
    if i < b.n then t := t - b.d[i] end;
    if t < 0 then t := t + Base; borrow := 1 else borrow := 0 end;
    a.d[i] := t
  end;
  (*@ invariant -: старшие нулевые разряды отброшены
      variant: a.n
  *)
  while (a.n > 0) & (a.d[a.n - 1] = 0) do dec(a.n) end
end Sub;

(*@ purpose: Учесть цифру d записи; frac -- цифра после точки.
    pre 20: (d >= 0) & (d <= 9)
    modifies: x
    example: цифры "0", "5" после точки дают D = 5, e10 = -2
*)
procedure Digit(var x: Decimal; d: integer; frac: boolean);
begin
  assert((d >= 0) & (d <= 9), 20);
  x.seen := true;
  if (x.nd = 0) & (d = 0) then
    if frac then dec(x.e10) end
  elsif x.nd < MaxDigits then
    MulAdd(x.num, 10, d); inc(x.nd);
    if frac then dec(x.e10) end
  else
    if ~frac then inc(x.e10) end;
    if d # 0 then x.sticky := true end
  end
end Digit;

(*@ purpose: Разобрать порядок записи с позиции i (e или E, знак, цифры) и прибавить к x.e10;
      без цифр порядок не учитывается.
    modifies: x
    example: "e-3" уменьшает x.e10 на 3
*)
procedure Exponent(s: array of char; i: integer; var x: Decimal);
  var e: integer; neg: boolean;
begin
  if (At(s, i) = "e") or (At(s, i) = "E") then
    inc(i); neg := At(s, i) = "-";
    if neg or (At(s, i) = "+") then inc(i) end;
    e := 0;
    (*@ invariant -: e -- значение цифр порядка до i, не больше MaxExp
        variant: len(s) - i
    *)
    while IsDigit(At(s, i)) do
      if e < MaxExp then e := e * 10 + ord(At(s, i)) - ord("0") end;
      inc(i)
    end;
    if neg then e := -e end;
    x.e10 := x.e10 + e
  end
end Exponent;

(*@ purpose: Разобрать вещественную запись s в x.
    modifies: x
    example: Parse("-1.25e2", x) -- x.neg, D = 125, e10 = 0
*)
procedure Parse(s: array of char; var x: Decimal);
  var i: integer;
begin
  x.seen := false; x.sticky := false; x.nd := 0; x.e10 := 0; x.num.n := 0;
  i := 0; Lead(s, i, x.neg);
  (*@ invariant -: цифры s[.. i - 1] учтены
      variant: len(s) - i
  *)
  while IsDigit(At(s, i)) do Digit(x, ord(At(s, i)) - ord("0"), false); inc(i) end;
  if At(s, i) = "." then
    inc(i);
    (*@ invariant -: цифры s[.. i - 1] учтены
        variant: len(s) - i
    *)
    while IsDigit(At(s, i)) do Digit(x, ord(At(s, i)) - ord("0"), true); inc(i) end
  end;
  if x.seen then Exponent(s, i, x) end
end Parse;

(*@ purpose: q * 2^e, вычисленное точно (значение представимо).
    modifies: -
    example: Scale(3, -1) = 1.5
*)
procedure Scale(q: longint; e: integer): longreal;
  var result: longreal;
begin
  result := q;
  (*@ invariant -: result = q * 2^(начальное e - e)
      variant: abs(e)
  *)
  while e # 0 do
    if e > 0 then result := result * 2.0D0; dec(e)
    else result := result * 0.5D0; inc(e)
    end
  end;
  return result
end Scale;

(*@ purpose: Бесконечность.
    modifies: -
*)
procedure Inf(): longreal;
  var result: longreal;
begin
  result := max(longreal);
  result := result + result;
  return result
end Inf;

(*@ purpose: Округлить num / den * 2^b к ближайшему числу double, где den <= num < 2 * den.
    pre 20: (b >= -1075) & (b <= 1023)
    modifies: num
    example: num = 3, den = 2, b = 0 -- 1.5
*)
procedure Round(var num, den: Big; b: integer; sticky: boolean): longreal;
  var result: longreal; p, i, c, e2: integer; q: longint;
begin
  assert((b >= -1075) & (b <= 1023), 20);
  p := 53;
  if b < -1022 then p := b + 1075 end;
  q := 0;
  (*@ invariant -: q -- первые i разрядов частного, num / den -- остаток, удвоенный
      variant: p - i
  *)
  for i := 1 to p do
    q := q * 2;
    if Cmp(num, den) >= 0 then Sub(num, den); inc(q) end;
    Shl(num, 1)
  end;
  c := Cmp(num, den);
  if (c > 0) or (c = 0) & (sticky or (q mod 2 = 1)) then inc(q) end;
  e2 := b - p + 1;
  if q = Two53 then q := Two52; inc(e2) end;
  if e2 + 52 > 1023 then result := Inf() else result := Scale(q, e2) end;
  return result
end Round;

(*@ purpose: Значение разобранной записи x без знака.
    modifies: x
    example: при D = 125, e10 = -2 -- 1.25
*)
procedure Value(var x: Decimal): longreal;
  var result: longreal; den: Big; b: integer;
begin
  result := 0.0D0;
  if x.nd + x.e10 > 311 then result := Inf()
  elsif (x.nd > 0) & (x.nd + x.e10 >= -330) then
    den.n := 1; den.d[0] := 1;
    if x.e10 >= 0 then Pow10(x.num, x.e10) else Pow10(den, -x.e10) end;
    b := Bits(x.num) - Bits(den);
    if b > 0 then Shl(den, b) elsif b < 0 then Shl(x.num, -b) end;
    if Cmp(x.num, den) < 0 then Shl(x.num, 1); dec(b) end;
    if b > 1023 then result := Inf()
    elsif b >= -1075 then result := Round(x.num, den, b, x.sticky)
    end
  end;
  return result
end Value;

(*@ purpose: Вещественное из записи s (как atof), правильно округлённое.
    modifies: -
    example: LongRealVal("0.1") -- ближайшее к 0.1 число double
*)
procedure LongRealVal*(s: array of char): longreal;
  var result: longreal; x: Decimal;
begin
  Parse(s, x);
  result := Value(x);
  if x.seen & x.neg then result := -result end;
  return result
end LongRealVal;

(*@ purpose: Вещественное одинарной точности из записи s: LongRealVal, округлённое до real.
    modifies: -
    example: RealVal("1.5") = 1.5
*)
procedure RealVal*(s: array of char): real;
  var result: real;
begin
  result := short(LongRealVal(s));
  return result
end RealVal;

end Conv.
