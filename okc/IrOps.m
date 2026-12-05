(*@ module: IrOps
    kind: lib
    purpose: Операции над значениями в IR: преобразования типов, арифметика, множества,
      сравнения, принадлежность множеству.
    note: Операнды -- временные значения уже приведённых типов (приводит вызывающий через
      Convert). Целые операции заворачиваются (без nsw), div и mod -- через okc.div и
      okc.mod с проверкой делителя на ноль. Знаки сравниваются без знака. Вещественные
      сравнения упорядоченные (o..), кроме # (une). Операции op -- коды лексем Scan.
*)
module IrOps;

import IrCtx, IrType, Scan, Types;

const
  OpPlus* = Scan.Plus; OpLeq* = Scan.Leq; OpGeq* = Scan.Geq;   (* для IrStmt *)

(*@ purpose: Вид числового типа t для операций: 1 -- целое, 2 -- вещественное, 3 --
      множество, 4 -- знак, 0 -- прочее.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: Class(g, Types.TLong) = 1
*)
procedure Class(g: IrCtx.Gen; t: integer): integer;
  var result, k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  k := Types.Kind(g.c.types, t);
  if (k = Types.TInt) or (k = Types.TLong) then result := 1
  elsif (k = Types.TReal) or (k = Types.TLongReal) then result := 2
  elsif k = Types.TSet then result := 3
  elsif (k = Types.TChar) or (k = Types.TString) then result := 4
  else result := 0
  end;
  return result
end Class;

(*@ purpose: Дописать команду "%t.r = text V(t) %t.a to V(dst)" и вернуть r.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (a >= 1) & (src >= 1) & (dst >= 1)
    post 60: result = g.temps
    modifies: g^, g.out^
*)
procedure Cast(g: IrCtx.Gen; text: array of char; a, src, dst: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((a >= 1) & (src >= 1) & (dst >= 1), 21);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, text); IrCtx.S(g, " "); IrCtx.V(g, src); IrCtx.S(g, " ");
  IrCtx.T(g, a); IrCtx.S(g, " to "); IrCtx.V(g, dst); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Cast;

(*@ purpose: Привести значение a типа src к типу dst (расширение и сужение целых и
      вещественных, целое в вещественное); при одинаковом представлении -- само a.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (a >= 1) & (a <= g.temps)
    pre 22: (src >= 1) & (src < Types.Count(g.c.types))
      & (dst >= 1) & (dst < Types.Count(g.c.types))
    post 60: (result >= 1) & (result <= g.temps)
    modifies: g^, g.out^
    example: Convert(g, a, Types.TInt, Types.TLongReal) дописывает sitofp i32 к double
*)
procedure Convert*(g: IrCtx.Gen; a, src, dst: integer): integer;
  var result, f, t: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((a >= 1) & (a <= g.temps), 21);
  assert((src >= 1) & (src < Types.Count(g.c.types)) & (dst >= 1)
    & (dst < Types.Count(g.c.types)), 22);
  f := Types.Kind(g.c.types, src); t := Types.Kind(g.c.types, dst);
  result := a;
  if (f = t) or (Class(g, src) = 0) or (Class(g, dst) = 0) then (* то же представление *)
  elsif (f = Types.TInt) & (t = Types.TLong) then result := Cast(g, "sext", a, src, dst)
  elsif (f = Types.TLong) & (t = Types.TInt) then result := Cast(g, "trunc", a, src, dst)
  elsif (Class(g, src) = 1) & (Class(g, dst) = 2) then result := Cast(g, "sitofp", a, src, dst)
  elsif (f = Types.TReal) & (t = Types.TLongReal) then result := Cast(g, "fpext", a, src, dst)
  elsif (f = Types.TLongReal) & (t = Types.TReal) then result := Cast(g, "fptrunc", a, src, dst)
  end;
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end Convert;

(*@ purpose: Дописать "%t.r = text V(t) %t.a, %t.b" и вернуть r.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (a >= 1) & (b >= 1) & (t >= 1)
    post 60: result = g.temps
    modifies: g^, g.out^
*)
procedure Bin(g: IrCtx.Gen; text: array of char; a, b, t: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((a >= 1) & (b >= 1) & (t >= 1), 21);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, text); IrCtx.S(g, " "); IrCtx.V(g, t); IrCtx.S(g, " ");
  IrCtx.T(g, a); IrCtx.S(g, ", "); IrCtx.T(g, b); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Bin;

(*@ purpose: div или mod (isMod) целых a и b типа t с проверкой делителя в строке line.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (a >= 1) & (b >= 1)
    pre 22: (t = Types.TInt) or (t = Types.TLong)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: (-7) div 2 = -4
*)
procedure DivMod(g: IrCtx.Gen; a, b, t: integer; isMod: boolean; line: integer): integer;
  var result, ok: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((a >= 1) & (b >= 1), 21);
  assert((t = Types.TInt) or (t = Types.TLong), 22);
  ok := IrCtx.Temp(g);
  IrCtx.Def(g, ok); IrCtx.S(g, "icmp ne "); IrCtx.V(g, t); IrCtx.S(g, " "); IrCtx.T(g, b);
  IrCtx.S(g, ", 0"); IrCtx.Ln(g);
  IrCtx.Check(g, ok, IrCtx.TrapDiv, line);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "call "); IrCtx.V(g, t);
  if isMod then IrCtx.S(g, " @okc.mod.") else IrCtx.S(g, " @okc.div.") end;
  IrCtx.V(g, t); IrCtx.S(g, "("); IrCtx.V(g, t); IrCtx.S(g, " "); IrCtx.T(g, a); IrCtx.S(g, ", ");
  IrCtx.V(g, t); IrCtx.S(g, " "); IrCtx.T(g, b); IrCtx.S(g, ")"); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end DivMod;

(*@ purpose: Разность множеств a - b (a and not b).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (a >= 1) & (b >= 1)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: {1, 2} - {2} = {1}
*)
procedure SetDiff(g: IrCtx.Gen; a, b: integer): integer;
  var result, nb: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((a >= 1) & (b >= 1), 21);
  nb := IrCtx.Temp(g);
  IrCtx.Def(g, nb); IrCtx.S(g, "xor i32 "); IrCtx.T(g, b); IrCtx.S(g, ", -1"); IrCtx.Ln(g);
  result := Bin(g, "and", a, nb, Types.TSet);
  assert(result = g.temps, 60);
  return result
end SetDiff;

(*@ purpose: Арифметическая операция op (+ - * / div mod) над a и b типа t (результат того
      же типа t); деление на ноль в div и mod -- ловушка в строке line.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (a >= 1) & (b >= 1) & (t >= 1) & (t < Types.Count(g.c.types))
    pre 22: Class(g, t) # 0
    post 60: result = g.temps
    modifies: g^, g.out^
    example: Arith(g, Scan.Plus, a, b, Types.TInt, 1) дописывает add i32
*)
procedure Arith*(g: IrCtx.Gen; op, a, b, t, line: integer): integer;
  var result, c: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((a >= 1) & (b >= 1) & (t >= 1) & (t < Types.Count(g.c.types)), 21);
  assert(Class(g, t) # 0, 22);
  c := Class(g, t);
  if (op = Scan.KwDiv) or (op = Scan.KwMod) then
    result := DivMod(g, a, b, Types.Kind(g.c.types, t), op = Scan.KwMod, line)
  elsif c = 3 then
    if op = Scan.Plus then result := Bin(g, "or", a, b, t)
    elsif op = Scan.Minus then result := SetDiff(g, a, b)
    elsif op = Scan.Times then result := Bin(g, "and", a, b, t)
    else result := Bin(g, "xor", a, b, t)
    end
  elsif c = 2 then
    if op = Scan.Plus then result := Bin(g, "fadd", a, b, t)
    elsif op = Scan.Minus then result := Bin(g, "fsub", a, b, t)
    elsif op = Scan.Times then result := Bin(g, "fmul", a, b, t)
    else result := Bin(g, "fdiv", a, b, t)
    end
  elsif op = Scan.Plus then result := Bin(g, "add", a, b, t)
  elsif op = Scan.Minus then result := Bin(g, "sub", a, b, t)
  else result := Bin(g, "mul", a, b, t)
  end;
  assert(result = g.temps, 60);
  return result
end Arith;

(*@ purpose: Условие сравнения для op: целые со знаком, без знака (знаки) или вещественные.
    pre 20: g # nil
    pre 21: (op >= Scan.Eql) & (op <= Scan.Geq)
    modifies: g.out^
    example: Cond(g, Scan.Lss, 1) дописывает slt
*)
procedure Cond(g: IrCtx.Gen; op, c: integer);
begin
  assert(g # nil, 20);
  assert((op >= Scan.Eql) & (op <= Scan.Geq), 21);
  if c = 2 then
    if op = Scan.Eql then IrCtx.S(g, "oeq") elsif op = Scan.Neq then IrCtx.S(g, "une")
    elsif op = Scan.Lss then IrCtx.S(g, "olt") elsif op = Scan.Leq then IrCtx.S(g, "ole")
    elsif op = Scan.Gtr then IrCtx.S(g, "ogt") else IrCtx.S(g, "oge")
    end
  elsif op = Scan.Eql then IrCtx.S(g, "eq")
  elsif op = Scan.Neq then IrCtx.S(g, "ne")
  else
    if c = 4 then IrCtx.S(g, "u") else IrCtx.S(g, "s") end;
    if op = Scan.Lss then IrCtx.S(g, "lt") elsif op = Scan.Leq then IrCtx.S(g, "le")
    elsif op = Scan.Gtr then IrCtx.S(g, "gt") else IrCtx.S(g, "ge")
    end
  end
end Cond;

(*@ purpose: Сравнение op значений a и b типа t (скалярного); результат i1.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (a >= 1) & (b >= 1) & (t >= 1) & (t < Types.Count(g.c.types))
    pre 22: (op >= Scan.Eql) & (op <= Scan.Geq) & IrType.IsScalar(g.c.types, t)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: Compare(g, Scan.Lss, a, b, Types.TChar) дописывает icmp ult i8
*)
procedure Compare*(g: IrCtx.Gen; op, a, b, t: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((a >= 1) & (b >= 1) & (t >= 1) & (t < Types.Count(g.c.types)), 21);
  assert((op >= Scan.Eql) & (op <= Scan.Geq) & IrType.IsScalar(g.c.types, t), 22);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result);
  if Class(g, t) = 2 then IrCtx.S(g, "fcmp ") else IrCtx.S(g, "icmp ") end;
  Cond(g, op, Class(g, t)); IrCtx.S(g, " "); IrCtx.V(g, t); IrCtx.S(g, " "); IrCtx.T(g, a);
  IrCtx.S(g, ", "); IrCtx.T(g, b); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Compare;

(*@ purpose: Сравнение op строк (адрес и длина i64 каждой) через okc.strcmp; результат i1.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (a >= 1) & (na >= 1) & (b >= 1) & (nb >= 1)
    pre 22: (op >= Scan.Eql) & (op <= Scan.Geq)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: s = "abc"
*)
procedure StrCompare*(g: IrCtx.Gen; op, a, na, b, nb: integer): integer;
  var result, d, z: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((a >= 1) & (na >= 1) & (b >= 1) & (nb >= 1), 21);
  assert((op >= Scan.Eql) & (op <= Scan.Geq), 22);
  d := IrCtx.Temp(g);
  IrCtx.Def(g, d); IrCtx.S(g, "call i32 @okc.strcmp(ptr "); IrCtx.T(g, a); IrCtx.S(g, ", i64 ");
  IrCtx.T(g, na); IrCtx.S(g, ", ptr "); IrCtx.T(g, b); IrCtx.S(g, ", i64 "); IrCtx.T(g, nb);
  IrCtx.S(g, ")"); IrCtx.Ln(g);
  z := IrCtx.Const(g, Types.TInt, 0);
  result := Compare(g, op, d, z, Types.TInt);
  assert(result = g.temps, 60);
  return result
end StrCompare;

(*@ purpose: x in s: x -- целое типа t, s -- множество; ложь при x вне 0..31.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (x >= 1) & (s >= 1)
    pre 22: (t = Types.TInt) or (t = Types.TLong)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: 3 in {1..5} -- истина
*)
procedure In*(g: IrCtx.Gen; x, t, s: integer): integer;
  var result, w, ok, sh, bit, nz: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((x >= 1) & (s >= 1), 21);
  assert((t = Types.TInt) or (t = Types.TLong), 22);
  w := IrCtx.Wide(g, x, t);
  ok := IrCtx.Temp(g);
  IrCtx.Def(g, ok); IrCtx.S(g, "icmp ult i64 "); IrCtx.T(g, w); IrCtx.S(g, ", 32"); IrCtx.Ln(g);
  sh := IrCtx.Temp(g);
  IrCtx.Def(g, sh); IrCtx.S(g, "trunc i64 "); IrCtx.T(g, w); IrCtx.S(g, " to i32"); IrCtx.Ln(g);
  bit := IrCtx.Temp(g);
  IrCtx.Def(g, bit); IrCtx.S(g, "lshr i32 "); IrCtx.T(g, s); IrCtx.S(g, ", "); IrCtx.T(g, sh);
  IrCtx.Ln(g);
  nz := IrCtx.Temp(g);
  IrCtx.Def(g, nz); IrCtx.S(g, "trunc i32 "); IrCtx.T(g, bit); IrCtx.S(g, " to i1"); IrCtx.Ln(g);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "select i1 "); IrCtx.T(g, ok); IrCtx.S(g, ", i1 ");
  IrCtx.T(g, nz); IrCtx.S(g, ", i1 false"); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end In;

(*@ purpose: Унарная операция op (минус, тильда) над a типа t; плюс даёт само a.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (a >= 1) & (t >= 1) & (t < Types.Count(g.c.types))
    post 60: (result >= 1) & (result <= g.temps)
    modifies: g^, g.out^
    example: -x для x: real дописывает fneg float
*)
procedure Unary*(g: IrCtx.Gen; op, a, t: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((a >= 1) & (t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := a;
  if op = Scan.Plus then (* без изменений *)
  else
    result := IrCtx.Temp(g); IrCtx.Def(g, result);
    if Class(g, t) = 2 then IrCtx.S(g, "fneg "); IrCtx.V(g, t); IrCtx.S(g, " "); IrCtx.T(g, a)
    elsif (Class(g, t) = 1) & (op = Scan.Minus) then
      IrCtx.S(g, "sub "); IrCtx.V(g, t); IrCtx.S(g, " 0, "); IrCtx.T(g, a)
    elsif Types.Kind(g.c.types, t) = Types.TBool then IrCtx.S(g, "xor i1 "); IrCtx.T(g, a);
      IrCtx.S(g, ", true")
    else IrCtx.S(g, "xor i32 "); IrCtx.T(g, a); IrCtx.S(g, ", -1")
    end;
    IrCtx.Ln(g)
  end;
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end Unary;

end IrOps.
