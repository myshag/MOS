(*@ module: CheckOps
    kind: lib
    purpose: Типы результатов операций Оберона-К и вычисление операций над константами.
    note: Типы операндов и результатов задаёт BinaryType и UnaryType (0 -- операция недопустима).
      Fold и FoldUnary вычисляют операции над целыми, знаками, булевыми (0 и 1) и множествами
      (битовая маска 0 .. 2^32-1); результат не проверяется на попадание в тип -- это Fits.
      div и mod -- с округлением вниз, как в Обероне.
*)
module CheckOps;

import Scan, TypeRel, Types;

const
  SetBits = 32;
  MaxSet = 4294967295;        (* 2^32 - 1 *)

(*@ purpose: Тип результата бинарной операции op (вид лексемы) над операндами типов a и b;
      0, если операция к таким типам не применима; / над целыми даёт real.
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t))
    post 60: (result >= 0) & (result < Types.Count(t))
    modifies: -
    example: BinaryType(t, Scan.Plus, Types.TInt, Types.TLong) = Types.TLong
*)
procedure BinaryType*(t: Types.Table; op, a, b: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t)), 21);
  result := Types.NoType;
  if (op = Scan.Plus) or (op = Scan.Minus) or (op = Scan.Times) then
    if (Types.Kind(t, a) = Types.TSet) & (Types.Kind(t, b) = Types.TSet) then result := a
    else result := TypeRel.Common(t, a, b)
    end
  elsif op = Scan.Slash then
    if (Types.Kind(t, a) = Types.TSet) & (Types.Kind(t, b) = Types.TSet) then result := a
    elsif TypeRel.Common(t, a, b) = Types.NoType then (* не числа *)
    elsif TypeRel.IsReal(t, TypeRel.Common(t, a, b)) then result := TypeRel.Common(t, a, b)
    else result := Types.TReal
    end
  elsif (op = Scan.KwDiv) or (op = Scan.KwMod) then
    if TypeRel.IsInteger(t, a) & TypeRel.IsInteger(t, b) then result := TypeRel.Common(t, a, b) end
  elsif (op = Scan.And) or (op = Scan.KwOr) then
    if (Types.Kind(t, a) = Types.TBool) & (Types.Kind(t, b) = Types.TBool) then
      result := Types.TBool
    end
  elsif op = Scan.KwIn then
    if TypeRel.IsInteger(t, a) & (Types.Kind(t, b) = Types.TSet) then result := Types.TBool end
  elsif (op >= Scan.Eql) & (op <= Scan.Geq) then
    if TypeRel.Comparable(t, a, b, (op # Scan.Eql) & (op # Scan.Neq)) then
      result := Types.TBool
    end
  end;
  assert((result >= 0) & (result < Types.Count(t)), 60);
  return result
end BinaryType;

(*@ purpose: Тип результата унарной операции op (плюс, минус или тильда) над операндом типа a;
      0, если операция неприменима.
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    post 60: (result >= 0) & (result < Types.Count(t))
    modifies: -
    example: UnaryType(t, Scan.Tilde, Types.TBool) = Types.TBool
*)
procedure UnaryType*(t: Types.Table; op, a: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  result := Types.NoType;
  if (op = Scan.Plus) or (op = Scan.Minus) then
    if TypeRel.IsNumeric(t, a) or (Types.Kind(t, a) = Types.TSet) then result := a end
  elsif op = Scan.Tilde then
    if Types.Kind(t, a) = Types.TBool then result := a end
  end;
  assert((result >= 0) & (result < Types.Count(t)), 60);
  return result
end UnaryType;

(*@ purpose: Значение v лежит в диапазоне типа ty: integer, longint, char, boolean, set.
    pre 20: t # nil
    pre 21: (ty >= 1) & (ty < Types.Count(t))
    modifies: -
    example: Fits(t, Types.TInt, 2147483648) = false
*)
procedure Fits*(t: Types.Table; ty: integer; v: longint): boolean;
  var result: boolean; k: integer;
begin
  assert(t # nil, 20);
  assert((ty >= 1) & (ty < Types.Count(t)), 21);
  k := Types.Kind(t, ty);
  if k = Types.TInt then result := (v >= -2147483648) & (v <= 2147483647)
  elsif k = Types.TChar then result := (v >= 0) & (v <= 255)
  elsif k = Types.TBool then result := (v = 0) or (v = 1)
  elsif k = Types.TSet then result := (v >= 0) & (v <= MaxSet)
  else result := true
  end;
  return result
end Fits;

(*@ purpose: Бит номер i (0 .. 31) маски x.
    pre 20: (x >= 0) & (x <= MaxSet) & (i >= 0) & (i < SetBits)
    post 60: (result = 0) or (result = 1)
    modifies: -
    example: Bit(5, 0) = 1
*)
procedure Bit(x: longint; i: integer): integer;
  var result: integer; k: integer;
begin
  assert((x >= 0) & (x <= MaxSet) & (i >= 0) & (i < SetBits), 20);
  for k := 1 to i do x := x div 2 end;
  result := short(x mod 2);
  assert((result = 0) or (result = 1), 60);
  return result
end Bit;

(*@ purpose: Операция op над масками множеств a и b: + объединение, - разность, * пересечение,
      / симметрическая разность; результат в v. Ложь, если op не такая операция.
    pre 20: (a >= 0) & (a <= MaxSet) & (b >= 0) & (b <= MaxSet)
    post 60: ~result or ((v >= 0) & (v <= MaxSet))
    modifies: v
    example: SetOp(Scan.Plus, 1, 2, v) даёт v = 3
*)
procedure SetOp(op: integer; a, b: longint; var v: longint): boolean;
  var result: boolean; i, x, y, r: integer; w: longint;
begin
  assert((a >= 0) & (a <= MaxSet) & (b >= 0) & (b <= MaxSet), 20);
  result := (op = Scan.Plus) or (op = Scan.Minus) or (op = Scan.Times) or (op = Scan.Slash);
  v := 0; w := 1;
  for i := 0 to SetBits - 1 do
    x := Bit(a, i); y := Bit(b, i);
    if op = Scan.Plus then r := x + y - x * y
    elsif op = Scan.Minus then r := x - x * y
    elsif op = Scan.Times then r := x * y
    else r := (x + y) mod 2
    end;
    v := v + r * w;
    w := w * 2
  end;
  assert(~result or ((v >= 0) & (v <= MaxSet)), 60);
  return result
end SetOp;

(*@ purpose: Сложить, вычесть или умножить a и b без переполнения longint; ложь при переполнении.
    pre 20: (op = Scan.Plus) or (op = Scan.Minus) or (op = Scan.Times)
    modifies: v
    example: Arith(Scan.Plus, max(longint), 1, v) = false
*)
procedure Arith(op: integer; a, b: longint; var v: longint): boolean;
  var result: boolean;
begin
  assert((op = Scan.Plus) or (op = Scan.Minus) or (op = Scan.Times), 20);
  v := 0;
  if op = Scan.Plus then
    result := ((b <= 0) or (a <= max(longint) - b)) & ((b >= 0) or (a >= min(longint) - b));
    if result then v := a + b end
  elsif op = Scan.Minus then
    result := ((b >= 0) or (a <= max(longint) + b)) & ((b <= 0) or (a >= min(longint) + b));
    if result then v := a - b end
  else
    result := (a = 0) or (b = 0) or ((abs(a) <= max(longint) div abs(b)) & (a # min(longint))
      & (b # min(longint)));
    if result then v := a * b end
  end;
  return result
end Arith;

(*@ purpose: Отношение op (Eql .. Geq) над a и b: v = 1 или 0.
    pre 20: (op >= Scan.Eql) & (op <= Scan.Geq)
    post 60: (v = 0) or (v = 1)
    modifies: v
    example: Relation(Scan.Lss, 1, 2, v) даёт v = 1
*)
procedure Relation(op: integer; a, b: longint; var v: longint);
  var r: boolean;
begin
  assert((op >= Scan.Eql) & (op <= Scan.Geq), 20);
  if op = Scan.Eql then r := a = b
  elsif op = Scan.Neq then r := a # b
  elsif op = Scan.Lss then r := a < b
  elsif op = Scan.Leq then r := a <= b
  elsif op = Scan.Gtr then r := a > b
  else r := a >= b
  end;
  if r then v := 1 else v := 0 end;
  assert((v = 0) or (v = 1), 60)
end Relation;

(*@ purpose: Вычислить a op b для констант; isSet -- операнды множества. Ложь, если операция не
      вычисляется (деление на ноль, переполнение, вещественное деление, неверный операнд).
    pre 20: (a >= min(longint)) & (b >= min(longint))
    modifies: v
    example: Fold(Scan.KwDiv, false, -7, 2, v) даёт v = -4
*)
procedure Fold*(op: integer; isSet: boolean; a, b: longint; var v: longint): boolean;
  var result: boolean;
begin
  assert((a >= min(longint)) & (b >= min(longint)), 20);
  v := 0; result := true;
  if (op = Scan.KwIn) then
    result := (a >= 0) & (a < SetBits) & (b >= 0) & (b <= MaxSet);
    if result then v := Bit(b, short(a)) end
  elsif isSet then
    if (op >= Scan.Eql) & (op <= Scan.Neq) then Relation(op, a, b, v)
    else result := (a >= 0) & (a <= MaxSet) & (b >= 0) & (b <= MaxSet) & SetOp(op, a, b, v)
    end
  elsif (op = Scan.Plus) or (op = Scan.Minus) or (op = Scan.Times) then result := Arith(op, a, b, v)
  elsif op = Scan.KwDiv then
    result := (b # 0) & ((b # -1) or (a # min(longint)));
    if result then v := a div b end
  elsif op = Scan.KwMod then
    result := b # 0;
    if result & (b = -1) then v := 0 elsif result then v := a mod b end
  elsif op = Scan.And then
    if (a # 0) & (b # 0) then v := 1 end
  elsif op = Scan.KwOr then
    if (a # 0) or (b # 0) then v := 1 end
  elsif (op >= Scan.Eql) & (op <= Scan.Geq) then Relation(op, a, b, v)
  else result := false
  end;
  return result
end Fold;

(*@ purpose: Вычислить унарную операцию op (плюс, минус, тильда) над константой a; isSet --
      операнд множество (минус -- дополнение до 32 бит). Ложь, если не вычисляется.
    modifies: v
    example: FoldUnary(Scan.Tilde, false, 1, v) даёт v = 0
*)
procedure FoldUnary*(op: integer; isSet: boolean; a: longint; var v: longint): boolean;
  var result: boolean;
begin
  v := 0; result := true;
  if op = Scan.Plus then v := a
  elsif (op = Scan.Minus) & isSet then
    result := (a >= 0) & (a <= MaxSet);
    if result then v := MaxSet - a end
  elsif op = Scan.Minus then
    result := a > min(longint);
    if result then v := -a end
  elsif op = Scan.Tilde then
    if a = 0 then v := 1 end
  else result := false
  end;
  return result
end FoldUnary;

end CheckOps.
