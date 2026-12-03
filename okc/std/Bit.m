(*@ module: Bit
    kind: lib
    purpose: Поразрядные операции над 32-разрядными целыми в дополнительном коде.
    note: Разряды вычисляются арифметикой: целое переводится в беззнаковое значение
      0 .. 2^32 - 1 типа longint, обрабатывается по разряду и переводится обратно.
*)
module Bit;

const
  Two31 = 2147483648;
  Two32 = 4294967296;
  OpAnd = 0; OpOr = 1; OpXor = 2;

(*@ purpose: Беззнаковое значение 32 разрядов x.
    post 60: (result >= 0) & (result < Two32)
    modifies: -
    example: Unsigned(-1) = 4294967295
*)
procedure Unsigned(x: integer): longint;
  var result: longint;
begin
  result := x;
  if result < 0 then result := result + Two32 end;
  assert((result >= 0) & (result < Two32), 60);
  return result
end Unsigned;

(*@ purpose: Поразрядная операция op над x и y.
    pre 20: (op >= OpAnd) & (op <= OpXor)
    modifies: -
    example: Apply(OpXor, 6, 3) = 5
*)
procedure Apply(op, x, y: integer): integer;
  var result, k: integer; a, b, r, p: longint; da, db: longint;
begin
  assert((op >= OpAnd) & (op <= OpXor), 20);
  a := Unsigned(x); b := Unsigned(y); r := 0; p := 1;
  (*@ invariant -: r -- результат для разрядов 0 .. k - 1; p = 2^k
      variant: 32 - k
  *)
  for k := 0 to 31 do
    da := a mod 2; db := b mod 2;
    if op = OpAnd then r := r + da * db * p
    elsif op = OpOr then r := r + (da + db - da * db) * p
    else r := r + (da + db) mod 2 * p
    end;
    a := a div 2; b := b div 2; p := p * 2
  end;
  if r >= Two31 then r := r - Two32 end;
  result := short(r);
  return result
end Apply;

(*@ purpose: Поразрядное И.
    modifies: -
    example: And(12, 10) = 8
*)
procedure And*(x, y: integer): integer;
  var result: integer;
begin
  result := Apply(OpAnd, x, y);
  return result
end And;

(*@ purpose: Поразрядное ИЛИ.
    modifies: -
    example: Or(12, 10) = 14
*)
procedure Or*(x, y: integer): integer;
  var result: integer;
begin
  result := Apply(OpOr, x, y);
  return result
end Or;

(*@ purpose: Поразрядное исключающее ИЛИ.
    modifies: -
    example: Xor(12, 10) = 6
*)
procedure Xor*(x, y: integer): integer;
  var result: integer;
begin
  result := Apply(OpXor, x, y);
  return result
end Xor;

(*@ purpose: Поразрядное НЕ: -x - 1 в дополнительном коде.
    modifies: -
    example: Not(0) = -1
*)
procedure Not*(x: integer): integer;
  var result: integer;
begin
  result := -x - 1;
  return result
end Not;

end Bit.
