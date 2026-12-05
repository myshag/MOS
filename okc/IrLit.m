(*@ module: IrLit
    kind: lib
    purpose: Литералы в IR: вещественные числа (точное шестнадцатеричное представление IEEE) и
      строковые константы (глобальные массивы знаков); адрес входа обработчика прерывания
      Machine.ProcAdr (Y-5, константа-адрес; сам вход выводит IrSystem).
    note: LLVM принимает вещественную константу только в точном виде, поэтому литерал
      переводится в число Conv.LongRealVal (как в obc), а затем его биты IEEE 754 вычисляются
      точной арифметикой (умножение и деление на 2 точны). Для real значение сначала
      округляется до real. Строка-литерал -- @.s.k в g.glob; строковая константа программы с
      объектом o -- @.c.o (её описывает модуль, где она объявлена: Define).
*)
module IrLit;

import Ast, Conv, IrBuf, IrCtx, IrLoc, Symbols, Types;

const
  TextLen = 512;     (* наибольшая длина текста литерала с 0X *)
  Two26 = 67108864.0D0;           (* 2^26 *)
  Two52 = 4503599627370496.0D0;   (* 2^52 *)
  Two53 = 9007199254740992.0D0;   (* 2^53 *)
  ExpBias = 1023;
  Low29 = 536870912;   (* 2^29: младшие биты мантиссы double, которых нет у float *)
  MaxSteps = 2200;   (* больше любого числа удвоений между 2^-1074 и 2^1024 *)
  InfBits = 9218868437227405312;   (* 7FF0000000000000H *)

(*@ purpose: Целое значение неотрицательного целого m < 2^53 (entier в obc возвращает только
      32 бита, поэтому m делится на две части меньше 2^27).
    pre 20: (m >= 0.0D0) & (m < Two53)
    post 60: result >= 0
    modifies: -
    example: Whole(6755399441055744.0D0) = 6755399441055744
*)
procedure Whole(m: longreal): longint;
  var result, hi: longint;
begin
  assert((m >= 0.0D0) & (m < Two53), 20);
  hi := entier(m / Two26);
  result := hi * 67108864 + entier(m - hi * Two26);
  assert(result >= 0, 60);
  return result
end Whole;

(*@ purpose: Биты IEEE 754 двойной точности неотрицательного конечного или бесконечного x.
    pre 20: x >= 0.0D0
    post 60: result >= 0
    modifies: -
    example: Bits(1.0D0) = 3FF0000000000000H
*)
procedure Bits(x: longreal): longint;
  var result: longint; m: longreal; e, i: integer;
begin
  assert(x >= 0.0D0, 20);
  m := x; e := 0; i := 0;
  (*@ invariant -: x = m * 2^e
      variant: MaxSteps - i
  *)
  while (m >= Two53) & (i < MaxSteps) do m := m / 2.0D0; inc(e); inc(i) end;
  (*@ invariant -: x = m * 2^e
      variant: MaxSteps - i
  *)
  while (m < Two52) & (m > 0.0D0) & (i < MaxSteps) do m := m * 2.0D0; dec(e); inc(i) end;
  if m = 0.0D0 then result := 0
  elsif (i >= MaxSteps) or (e + 52 + ExpBias >= 2047) then result := InfBits
  elsif e + 52 + ExpBias >= 1 then
    result := long(e + 52 + ExpBias) * 4503599627370496 + Whole(m) - 4503599627370496
  else
    i := 1 - (e + 52 + ExpBias);
    (*@ invariant -: m * 2^-i -- субнормальная мантисса
        variant: i
    *)
    while i > 0 do m := m / 2.0D0; dec(i) end;
    result := Whole(m)
  end;
  assert(result >= 0, 60);
  return result
end Bits;

(*@ purpose: Биты b числа double, округлённого до точности float (23 бита мантиссы, к
      ближайшему, при равенстве -- к чётному); перенос в порядок получается сам.
    pre 20: b >= 0
    post 60: result >= 0
    modifies: -
    example: биты 1.1D0 дают биты ближайшего к 1.1 числа float
*)
procedure ToFloat(b: longint): longint;
  var result, low: longint;
begin
  assert(b >= 0, 20);
  low := b mod Low29;
  result := b - low;
  if (low > Low29 div 2) or (low = Low29 div 2) & ((b div Low29) mod 2 = 1) then
    result := result + Low29
  end;
  assert(result >= 0, 60);
  return result
end ToFloat;

(*@ purpose: Дописать 16 шестнадцатеричных цифр числа v (0 <= v) с префиксом 0x.
    pre 20: g # nil
    pre 21: v >= 0
    modifies: g.out^
    example: Hex(g, 1) дописывает 0x0000000000000001
*)
procedure Hex(g: IrCtx.Gen; v: longint);
  var digits: array 17 of char; k, d: integer;
begin
  assert(g # nil, 20);
  assert(v >= 0, 21);
  digits[16] := 0X;
  for k := 15 to 0 by -1 do
    d := short(v mod 16); v := v div 16;
    if d < 10 then digits[k] := chr(ord("0") + d) else digits[k] := chr(ord("A") + d - 10) end
  end;
  IrCtx.S(g, "0x"); IrCtx.S(g, digits)
end Hex;

(*@ purpose: Временное значение вещественного литерала n (тип real или longreal по семантике).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NRealLit)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: 1.5 даёт bitcast double 0x3FF8000000000000 to float
*)
procedure Real*(g: IrCtx.Gen; n: integer): integer;
  var result, t, k, s: integer; text: array TextLen of char; x: longreal; bits: longint;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NRealLit), 21);
  t := IrCtx.TypeOf(g, n);
  s := Ast.Str(g.c.tree, n);
  text[0] := "0"; text[1] := 0X;
  if (s >= 0) & (Ast.StringLength(g.c.tree, s) < TextLen) then Ast.GetString(g.c.tree, s, text) end;
  for k := 0 to TextLen - 1 do
    if text[k] = "D" then text[k] := "E" end
  end;
  x := Conv.LongRealVal(text);
  bits := Bits(abs(x));
  if Types.Kind(g.c.types, t) = Types.TReal then bits := ToFloat(bits) end;
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "bitcast "); IrCtx.V(g, t); IrCtx.S(g, " ");
  Hex(g, bits); IrCtx.S(g, " to "); IrCtx.V(g, t); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Real;

(*@ purpose: Описать в g.glob строковую константу @.s.k из n первых знаков s; результат k.
    pre 20: g # nil
    pre 21: (n >= 0) & (n <= len(s))
    post 60: result = g.strings
    modifies: g^, g.glob^
    example: Global(g, "ab", 2) описывает @.s.1 = private unnamed_addr constant [3 x i8] c"ab\00"
*)
procedure Global(g: IrCtx.Gen; s: array of char; n: integer): integer;
  var result: integer;
begin
  assert(g # nil, 20);
  assert((n >= 0) & (n <= len(s)), 21);
  inc(g.strings); result := g.strings;
  IrBuf.Str(g.glob, "@.s."); IrBuf.Int(g.glob, result);
  IrBuf.Str(g.glob, " = private unnamed_addr constant ["); IrBuf.Int(g.glob, n + 1);
  IrBuf.Str(g.glob, " x i8] "); IrBuf.Quoted(g.glob, s, n); IrBuf.Ln(g.glob);
  assert(result = g.strings, 60);
  return result
end Global;

(*@ purpose: Текст строкового литерала n и его длина.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NStringLit)
    post 60: (k >= 0) & (k < len(s))
    modifies: s, k
    example: для "abc" s = "abc", k = 3
*)
procedure Text(g: IrCtx.Gen; n: integer; var s: array of char; var k: integer);
  var str: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NStringLit), 21);
  str := Ast.Str(g.c.tree, n); k := 0; s[0] := 0X;
  if (str >= 0) & (Ast.StringLength(g.c.tree, str) < len(s)) then
    Ast.GetString(g.c.tree, str, s); k := Ast.StringLength(g.c.tree, str)
  end;
  assert((k >= 0) & (k < len(s)), 60)
end Text;

(*@ purpose: Место строкового значения узла n (тип -- строка): литерал, строковая константа
      программы или константа из одного знака.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Types.Kind(g.c.types, IrCtx.TypeOf(g, n)) = Types.TString)
    post 60: l.addr >= 1
    modifies: g^, g.out^, g.glob^, l
    example: для "abc" -- адрес @.s.k, тип строки длины 3
*)
procedure String*(g: IrCtx.Gen; n: integer; var l: IrLoc.Loc);
  var o, k, num: integer; s: array TextLen of char;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Types.Kind(g.c.types, IrCtx.TypeOf(g, n)) = Types.TString),
    21);
  IrLoc.Clear(l);
  l.ty := IrCtx.TypeOf(g, n);
  o := IrCtx.ObjOf(g, n);
  l.addr := IrCtx.Temp(g);
  if (o # Symbols.NoObj) & ~IrCtx.IsConst(g, n) then
    IrCtx.Def(g, l.addr); IrCtx.S(g, "getelementptr i8, ptr @.c."); IrCtx.I(g, o)
  else
    if IrCtx.IsConst(g, n) then
      s[0] := chr(short(IrCtx.Value(g, n) mod 256)); s[1] := 0X; k := 1
    elsif Ast.Kind(g.c.tree, n) = Ast.NStringLit then Text(g, n, s, k)
    else s[0] := 0X; k := 0
    end;
    num := Global(g, s, k);
    IrCtx.Def(g, l.addr); IrCtx.S(g, "getelementptr i8, ptr @.s."); IrCtx.I(g, num)
  end;
  IrCtx.S(g, ", i64 0"); IrCtx.Ln(g);
  assert(l.addr >= 1, 60)
end String;

(*@ purpose: Место знака v как строки из одного знака (для параметра array of char): тип --
      знак, одна открытая размерность длины 2.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (v >= 0) & (v <= 255) & (t >= 1)
    post 60: (l.addr >= 1) & (l.dims = 1)
    modifies: g^, g.out^, g.glob^, l
    example: Char(g, 13, Types.TChar, l) -- c"\0D\00"
*)
procedure Char*(g: IrCtx.Gen; v: longint; t: integer; var l: IrLoc.Loc);
  var num: integer; s: array 2 of char;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((v >= 0) & (v <= 255) & (t >= 1), 21);
  s[0] := chr(short(v)); s[1] := 0X;
  num := Global(g, s, 1);
  IrLoc.Clear(l); l.ty := t; l.dims := 1;
  l.addr := IrCtx.Temp(g);
  IrCtx.Def(g, l.addr); IrCtx.S(g, "getelementptr i8, ptr @.s."); IrCtx.I(g, num);
  IrCtx.S(g, ", i64 0"); IrCtx.Ln(g);
  l.lens[0] := IrCtx.Temp(g);
  IrCtx.Def(g, l.lens[0]); IrCtx.S(g, "add i64 0, 2"); IrCtx.Ln(g);
  assert((l.addr >= 1) & (l.dims = 1), 60)
end Char;

(*@ purpose: Описать в g.glob строковую константу программы с объектом o и выражением e
      (литерал или имя другой строковой константы).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (o < Symbols.ObjCount(g.c.syms)) & Ast.IsNode(g.c.tree, e)
    modifies: g.glob^
    example: const S = "ab" даёт @.c.o = private unnamed_addr constant [3 x i8] c"ab\00"
*)
procedure Define*(g: IrCtx.Gen; o, e: integer);
  var k, other: integer; s: array TextLen of char;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (o < Symbols.ObjCount(g.c.syms)) & Ast.IsNode(g.c.tree, e), 21);
  IrBuf.Str(g.glob, "@.c."); IrBuf.Int(g.glob, o);
  other := IrCtx.ObjOf(g, e);
  if Ast.Kind(g.c.tree, e) = Ast.NStringLit then
    Text(g, e, s, k);
    IrBuf.Str(g.glob, " = private unnamed_addr constant ["); IrBuf.Int(g.glob, k + 1);
    IrBuf.Str(g.glob, " x i8] "); IrBuf.Quoted(g.glob, s, k)
  else
    k := Types.Len(g.c.types, short(Symbols.Get(g.c.syms, o, Symbols.FType)));
    IrBuf.Str(g.glob, " = private alias ["); IrBuf.Int(g.glob, k + 1);
    IrBuf.Str(g.glob, " x i8], ptr @.c."); IrBuf.Int(g.glob, other)
  end;
  IrBuf.Ln(g.glob)
end Define;

(*@ purpose: Вызов n -- Machine.ProcAdr (Y-5).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: -
    example: IsProcAdr(g, n) для Machine.ProcAdr(Tick) -- истина
*)
procedure IsProcAdr*(g: IrCtx.Gen; n: integer): boolean;
  var result: boolean; f, q: integer; s: array 16 of char;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  result := false; f := Ast.Child(g.c.tree, n, 0);
  if (f # Ast.NoNode) & (Ast.Kind(g.c.tree, f) = Ast.NSelect)
      & (Ast.StringLength(g.c.tree, Ast.Str(g.c.tree, f)) < len(s)) then
    Ast.GetString(g.c.tree, Ast.Str(g.c.tree, f), s); q := Ast.Child(g.c.tree, f, 0);
    if (s = "ProcAdr") & (q # Ast.NoNode) & (Ast.Kind(g.c.tree, q) = Ast.NIdent)
        & (Ast.StringLength(g.c.tree, Ast.Str(g.c.tree, q)) < len(s)) then
      Ast.GetString(g.c.tree, Ast.Str(g.c.tree, q), s); result := s = "Machine"
    end
  end;
  return result
end IsProcAdr;

(*@ purpose: Значение вызова n Machine.ProcAdr(P): адрес входа обработчика P этого модуля
      или, у процедуры без клаузы interrupt, адрес её функции (вход задачи, KTask).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & IsProcAdr(g, n)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: %t.5 = ptrtoint ptr @"KTimer.Tick.%intr" to i64
*)
procedure ProcAdr*(g: IrCtx.Gen; n: integer): integer;
  var result, a, o: integer; name: array IrCtx.NameLen of char;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & IsProcAdr(g, n), 21);
  a := Ast.Child(g.c.tree, n, 1); name[0] := 0X;
  if (a # Ast.NoNode) & (Ast.StringLength(g.c.tree, Ast.Str(g.c.tree, a)) < len(name)) then
    Ast.GetString(g.c.tree, Ast.Str(g.c.tree, a), name)
  end;
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "ptrtoint ptr @"); IrCtx.S(g, 22X); IrCtx.S(g, g.modName);
  IrCtx.S(g, "."); IrCtx.S(g, name); o := 0;
  if a # Ast.NoNode then o := IrCtx.ObjOf(g, a) end;
  if (o >= 1) & (Symbols.Get(g.c.syms, o, Symbols.FFlags) div Symbols.Interrupt mod 2 = 1) then
    IrCtx.S(g, ".%intr")
  end;
  IrCtx.S(g, 22X); IrCtx.S(g, " to i64");
  IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end ProcAdr;

end IrLit.
