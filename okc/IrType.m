(*@ module: IrType
    kind: lib
    purpose: Типы LLVM IR для типов Оберона-К (docs/IR.md, раздел 3) и описания записей.
    note: boolean хранится как i8, а значение -- i1; массивы и записи значением не бывают
      (выражение такого типа даёт адрес, ptr). Запись номер n называется %T.n. Строка длины k
      хранится как [k+1 x i8] с завершающим 0X.
*)
module IrType;

import IrBuf, Types;

(*@ purpose: Тип t хранится в одном регистре (не массив, не запись и не строка).
    pre 20: ty # nil
    pre 21: (t >= 1) & (t < Types.Count(ty))
    modifies: -
    example: IsScalar(ty, Types.TInt) = true
*)
procedure IsScalar*(ty: Types.Table; t: integer): boolean;
  var result: boolean; k: integer;
begin
  assert(ty # nil, 20);
  assert((t >= 1) & (t < Types.Count(ty)), 21);
  k := Types.Kind(ty, t);
  result := (k # Types.KArray) & (k # Types.KRecord) & (k # Types.TString);
  return result
end IsScalar;

(*@ purpose: Тип t -- открытый массив.
    pre 20: ty # nil
    pre 21: (t >= 1) & (t < Types.Count(ty))
    modifies: -
    example: для array of char результат истина
*)
procedure IsOpen*(ty: Types.Table; t: integer): boolean;
  var result: boolean;
begin
  assert(ty # nil, 20);
  assert((t >= 1) & (t < Types.Count(ty)), 21);
  result := (Types.Kind(ty, t) = Types.KArray) & (Types.Len(ty, t) = Types.Open);
  return result
end IsOpen;

(*@ purpose: Число открытых размерностей типа t (0, если t не открытый массив).
    pre 20: ty # nil
    pre 21: (t >= 1) & (t < Types.Count(ty))
    post 60: result >= 0
    modifies: -
    example: для array of array of char результат 2
*)
procedure OpenDims*(ty: Types.Table; t: integer): integer;
  var result: integer;
begin
  assert(ty # nil, 20);
  assert((t >= 1) & (t < Types.Count(ty)), 21);
  result := 0;
  (*@ invariant -: result -- число пройденных открытых размерностей
      variant: t
  *)
  while IsOpen(ty, t) & (Types.Base(ty, t) < t) & (Types.Base(ty, t) >= 1) do
    inc(result); t := Types.Base(ty, t)
  end;
  if IsOpen(ty, t) then inc(result) end;
  assert(result >= 0, 60);
  return result
end OpenDims;

(*@ purpose: Дописать тип IR скалярного типа t (boolean -- i8 в памяти, i1 значением).
    pre 20: (b # nil) & (ty # nil)
    pre 21: (t >= 1) & (t < Types.Count(ty)) & IsScalar(ty, t)
    modifies: b^
    example: Scalar(b, ty, Types.TLong, false) дописывает i64
*)
procedure Scalar(b: IrBuf.Buf; ty: Types.Table; t: integer; inMemory: boolean);
  var k: integer;
begin
  assert((b # nil) & (ty # nil), 20);
  assert((t >= 1) & (t < Types.Count(ty)) & IsScalar(ty, t), 21);
  k := Types.Kind(ty, t);
  if k = Types.TBool then
    if inMemory then IrBuf.Str(b, "i8") else IrBuf.Str(b, "i1") end
  elsif k = Types.TChar then IrBuf.Str(b, "i8")
  elsif (k = Types.TInt) or (k = Types.TSet) then IrBuf.Str(b, "i32")
  elsif k = Types.TLong then IrBuf.Str(b, "i64")
  elsif k = Types.TReal then IrBuf.Str(b, "float")
  elsif k = Types.TLongReal then IrBuf.Str(b, "double")
  else IrBuf.Str(b, "ptr")
  end
end Scalar;

(*@ purpose: Дописать тип IR значения типа t в памяти (не открытого массива).
    pre 20: (b # nil) & (ty # nil)
    pre 21: (t >= 1) & (t < Types.Count(ty)) & ~IsOpen(ty, t)
    variant: t
    modifies: b^
    example: для array 4 of integer дописывает [4 x i32]
*)
procedure Mem*(b: IrBuf.Buf; ty: Types.Table; t: integer);
  var k: integer;
begin
  assert((b # nil) & (ty # nil), 20);
  assert((t >= 1) & (t < Types.Count(ty)) & ~IsOpen(ty, t), 21);
  k := Types.Kind(ty, t);
  if k = Types.KRecord then IrBuf.Str(b, "%T."); IrBuf.Int(b, t)
  elsif k = Types.TString then
    IrBuf.Char(b, "["); IrBuf.Int(b, Types.Len(ty, t) + 1); IrBuf.Str(b, " x i8]")
  elsif k # Types.KArray then Scalar(b, ty, t, true)
  elsif (Types.Base(ty, t) >= 1) & (Types.Base(ty, t) < t) & ~IsOpen(ty, Types.Base(ty, t)) then
    IrBuf.Char(b, "["); IrBuf.Int(b, Types.Len(ty, t)); IrBuf.Str(b, " x ");
    Mem(b, ty, Types.Base(ty, t)); IrBuf.Char(b, "]")
  else IrBuf.Str(b, "{}")   (* недостижимо после проверки *)
  end
end Mem;

(*@ purpose: Дописать тип IR значения типа t в регистре: скаляр (boolean -- i1) или ptr для
      массивов, записей и строк (их адрес).
    pre 20: (b # nil) & (ty # nil)
    pre 21: (t >= 1) & (t < Types.Count(ty))
    modifies: b^
    example: Val(b, ty, Types.TBool) дописывает i1
*)
procedure Val*(b: IrBuf.Buf; ty: Types.Table; t: integer);
begin
  assert((b # nil) & (ty # nil), 20);
  assert((t >= 1) & (t < Types.Count(ty)), 21);
  if IsScalar(ty, t) then Scalar(b, ty, t, false) else IrBuf.Str(b, "ptr") end
end Val;

(*@ purpose: Дописать тип i1 или i8 с атрибутом zeroext, иначе как Val (для параметров и
      результатов процедур).
    pre 20: (b # nil) & (ty # nil)
    pre 21: (t >= 1) & (t < Types.Count(ty))
    modifies: b^
    example: Arg(b, ty, Types.TChar) дописывает i8 zeroext
*)
procedure Arg*(b: IrBuf.Buf; ty: Types.Table; t: integer);
begin
  assert((b # nil) & (ty # nil), 20);
  assert((t >= 1) & (t < Types.Count(ty)), 21);
  Val(b, ty, t);
  if (Types.Kind(ty, t) = Types.TBool) or (Types.Kind(ty, t) = Types.TChar) then
    IrBuf.Str(b, " zeroext")
  end
end Arg;

(*@ purpose: Дописать строку описания записи rec: %T.rec = type { поля }.
    pre 20: (b # nil) & (ty # nil)
    pre 21: (rec >= 1) & (rec < Types.Count(ty)) & (Types.Kind(ty, rec) = Types.KRecord)
    modifies: b^
    example: для record x: integer; c: char end дописывает %T.12 = type { i32, i8 }
*)
procedure Define*(b: IrBuf.Buf; ty: Types.Table; rec: integer);
  var k: integer;
begin
  assert((b # nil) & (ty # nil), 20);
  assert((rec >= 1) & (rec < Types.Count(ty)) & (Types.Kind(ty, rec) = Types.KRecord), 21);
  IrBuf.Str(b, "%T."); IrBuf.Int(b, rec); IrBuf.Str(b, " = type {");
  for k := 0 to Types.MemberCount(ty, rec) - 1 do
    if k > 0 then IrBuf.Char(b, ",") end;
    IrBuf.Char(b, " "); Mem(b, ty, Types.MemberType(ty, rec, k))
  end;
  IrBuf.Str(b, " }"); IrBuf.Ln(b)
end Define;

(*@ purpose: Дописать описания всех записей таблицы с номерами from .. Count - 1.
    pre 20: (b # nil) & (ty # nil)
    pre 21: from >= 1
    modifies: b^
    example: DefineAll(b, ty, 1) описывает все записи программы
*)
procedure DefineAll*(b: IrBuf.Buf; ty: Types.Table; from: integer);
  var t: integer;
begin
  assert((b # nil) & (ty # nil), 20);
  assert(from >= 1, 21);
  for t := from to Types.Count(ty) - 1 do
    if Types.Kind(ty, t) = Types.KRecord then Define(b, ty, t) end
  end
end DefineAll;

end IrType.
