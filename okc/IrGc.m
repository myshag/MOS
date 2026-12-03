(*@ module: IrGc
    kind: lib
    purpose: Точный сборщик (docs/IR.md, раздел 3): описатели типов для сборщика, тройки
      переменных в кадре теневого стека, сохранение промежуточных указателей.
    note: Указатель для сборщика -- обычный (не линейный) указатель: его объект выделяет
      @okc_gcnew. Описатель типа T -- @okc.gc.T = { размер элемента, байты заголовка длин,
      число троек n, n троек (смещение, число, шаг) }: элемент -- T без открытых
      размерностей; тройка -- указатели по смещениям off, off + шаг, ... (число штук).
      Смещения и размеры -- константные выражения getelementptr от null, поэтому совпадают
      с раскладкой LLVM. Массив с указателями в начале пути сжимается в тройки (всё гнездо
      массивов -- одна размерность, шаг -- размер элемента), если так троек не больше, чем
      при раскрытии по элементам; внутри сжатого массива массивы раскрываются. Тип без
      указателей описателя не имеет (null). Описатели выводятся в g.glob по одному на тип
      (g.descs).
*)
module IrGc;

import IrBuf, IrCtx, IrType, TypeRel, Types;

const
  MaxDepth = 16;      (* глубина пути в элементе *)
  MaxNest = 64;       (* глубина вложенности записей и массивов *)
  Cap = 1000000000;   (* предел оценки числа троек *)

type
  (* путь от начала элемента к указателю; mul > 0 -- внутри сжатого массива: mul указателей
     с шагом -- размером типа stride *)
  Path = record
    elem, n, mul, stride, count: integer;
    first: boolean;
    idx: array MaxDepth of integer;
    rec: array MaxDepth of boolean
  end;

(*@ purpose: Тип t -- указатель для сборщика (обычный указатель).
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для pointer to R -- истина, для linear pointer to R -- ложь
*)
procedure IsPtr*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := (t > Types.NoType) & (t < Types.Count(g.c.types))
    & (Types.Kind(g.c.types, t) = Types.KPointer) & ~TypeRel.IsLinearPtr(g.c.types, t);
  return result
end IsPtr;

(*@ purpose: Элемент типа t: t без открытых размерностей.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: для array of array of P -- P
*)
procedure Elem(g: IrCtx.Gen; t: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := t;
  (*@ invariant -: result -- t без нескольких открытых размерностей
      variant: result
  *)
  while IrType.IsOpen(g.c.types, result) & (Types.Base(g.c.types, result) >= 1)
      & (Types.Base(g.c.types, result) < result) do
    result := Types.Base(g.c.types, result)
  end;
  return result
end Elem;

(*@ purpose: Значение типа t (вложенность не глубже depth) содержит указатели для сборщика
      (не заходя в указатели).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & (depth >= 0)
    pre 22: (depth > 0) or (Types.Kind(g.c.types, t) # Types.KArray)
      & (Types.Kind(g.c.types, t) # Types.KRecord)
    variant: depth
    modifies: -
    example: для record a: integer; p: P end -- истина
*)
procedure Holds(g: IrCtx.Gen; t, depth: integer): boolean;
  var result: boolean; k, i: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & (depth >= 0), 21);
  assert((depth > 0) or (Types.Kind(g.c.types, t) # Types.KArray)
    & (Types.Kind(g.c.types, t) # Types.KRecord), 22);
  k := Types.Kind(g.c.types, t); result := false;
  if k = Types.KPointer then result := IsPtr(g, t)
  elsif k = Types.KArray then result := Holds(g, Types.Base(g.c.types, t), depth - 1)
  elsif k = Types.KRecord then
    i := 0;
    (*@ invariant -: среди полей 0 .. i - 1 указатели есть, если result
        variant: Types.MemberCount(g.c.types, t) - i
    *)
    while ~result & (i < Types.MemberCount(g.c.types, t)) do
      result := Holds(g, Types.MemberType(g.c.types, t, i), depth - 1); inc(i)
    end
  end;
  return result
end Holds;

(*@ purpose: Значение типа t содержит указатели для сборщика (не заходя в указатели).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: для record a: integer; p: P end -- истина
*)
procedure HasPtr*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := Holds(g, t, MaxNest);
  return result
end HasPtr;

(*@ purpose: a * b с пределом Cap.
    pre 20: (a >= 0) & (b >= 0)
    post 60: (result >= 0) & (result <= Cap)
    modifies: -
    example: Mul(Cap, 2) = Cap
*)
procedure Mul(a, b: longint): longint;
  var result: longint;
begin
  assert((a >= 0) & (b >= 0), 20);
  if (a = 0) or (b = 0) then result := 0
  elsif a > Cap div b then result := Cap
  else result := a * b
  end;
  if result > Cap then result := Cap end;
  assert((result >= 0) & (result <= Cap), 60);
  return result
end Mul;

(*@ purpose: Гнездо фиксированных массивов t: в inner -- тип элемента не-массива, в levels --
      число уровней; результат -- общее число элементов (с пределом Cap).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & (Types.Kind(g.c.types, t) = Types.KArray)
    post 60: (levels >= 1) & (result >= 0)
    modifies: inner, levels
    example: для array 2 of array 3 of P -- 6, inner = P, levels = 2
*)
procedure Nest(g: IrCtx.Gen; t: integer; var inner, levels: integer): longint;
  var result: longint;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & (Types.Kind(g.c.types, t) = Types.KArray), 21);
  result := 1; inner := t; levels := 0;
  (*@ invariant -: result -- произведение длин levels уровней над inner
      variant: inner
  *)
  while (Types.Kind(g.c.types, inner) = Types.KArray) & (Types.Base(g.c.types, inner) >= 1)
      & (Types.Base(g.c.types, inner) < inner) do
    result := Mul(result, Types.Len(g.c.types, inner)); inc(levels);
    inner := Types.Base(g.c.types, inner)
  end;
  assert((levels >= 1) & (result >= 0), 60);
  return result
end Nest;

(*@ purpose: Число троек описателя значения типа t: inside -- внутри сжатого массива (массивы
      раскрываются), иначе -- с лучшим выбором для массивов (с пределом Cap).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    post 60: (result >= 0) & (result <= Cap)
    variant: t
    modifies: -
    example: для array 100 of P -- 1; для record a, b: P end -- 2
*)
procedure Cost(g: IrCtx.Gen; t: integer; inside: boolean): longint;
  var result, whole: longint; k, i, inner, levels: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  k := Types.Kind(g.c.types, t); result := 0;
  if ~HasPtr(g, t) then
  elsif k = Types.KPointer then result := 1
  elsif k = Types.KRecord then
    for i := 0 to Types.MemberCount(g.c.types, t) - 1 do
      result := result + Cost(g, Types.MemberType(g.c.types, t, i), inside);
      if result > Cap then result := Cap end
    end
  elsif inside then result := Mul(Types.Len(g.c.types, t), Cost(g, Types.Base(g.c.types, t), true))
  else
    whole := Nest(g, t, inner, levels);
    result := Mul(Types.Len(g.c.types, t), Cost(g, Types.Base(g.c.types, t), false));
    if (whole > 0) & (Cost(g, inner, true) <= result) then result := Cost(g, inner, true) end
  end;
  assert((result >= 0) & (result <= Cap), 60);
  return result
end Cost;

(*@ purpose: Дописать в g.glob тройку указателей по пути p.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (p.elem >= 1) & (p.n >= 0) & (p.n <= MaxDepth) & (p.mul >= 0)
    modifies: g.glob^, p
    example: [3 x i64] [i64 ptrtoint (ptr getelementptr (%T.5, ptr null, i64 0, i32 1) to i64),
      i64 1, i64 8]
*)
procedure Triple(g: IrCtx.Gen; var p: Path);
  var b: IrBuf.Buf; k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((p.elem >= 1) & (p.n >= 0) & (p.n <= MaxDepth) & (p.mul >= 0), 21);
  b := g.glob;
  if ~p.first then IrBuf.Str(b, ", ") end;
  p.first := false;
  IrBuf.Str(b, "[3 x i64] [i64 ");
  if p.n = 0 then IrBuf.Char(b, "0")
  else
    IrBuf.Str(b, "ptrtoint (ptr getelementptr ("); IrType.Mem(b, g.c.types, p.elem);
    IrBuf.Str(b, ", ptr null, i64 0");
    for k := 0 to p.n - 1 do
      if p.rec[k] then IrBuf.Str(b, ", i32 ") else IrBuf.Str(b, ", i64 ") end;
      IrBuf.Int(b, p.idx[k])
    end;
    IrBuf.Str(b, ") to i64)")
  end;
  if p.mul = 0 then IrBuf.Str(b, ", i64 1, i64 8]")
  else
    IrBuf.Str(b, ", i64 "); IrBuf.Int(b, p.mul);
    IrBuf.Str(b, ", i64 ptrtoint (ptr getelementptr ("); IrType.Mem(b, g.c.types, p.stride);
    IrBuf.Str(b, ", ptr null, i64 1) to i64)]")
  end
end Triple;

(*@ purpose: Шаг пути p: индекс k (поле записи, если isRec).
    pre 20: (p.n >= 0) & (p.n < MaxDepth)
    post 60: p.n = oldN + 1
    old oldN: p.n
    modifies: p
    example: Push(p, 0, false) -- элемент 0 массива
*)
procedure Push(var p: Path; k: integer; isRec: boolean);
  var oldN: integer;
begin
  assert((p.n >= 0) & (p.n < MaxDepth), 20);
  oldN := p.n;
  p.idx[p.n] := k; p.rec[p.n] := isRec; inc(p.n);
  assert(p.n = oldN + 1, 60)
end Push;

(*@ purpose: Войти в сжатое гнездо массивов: levels шагов с индексом 0, whole указателей с
      шагом -- размером inner.
    pre 20: (p.n >= 0) & (levels >= 1) & (p.n + levels <= MaxDepth)
    pre 21: (whole > 0) & (whole < Cap) & (inner >= 1)
    post 60: (p.n = oldN + levels) & (p.mul = whole)
    old oldN: p.n
    modifies: p
    example: для array 2 of array 3 of P -- путь 0, 0; mul = 6
*)
procedure Squeeze(var p: Path; whole: longint; inner, levels: integer);
  var i, oldN: integer;
begin
  assert((p.n >= 0) & (levels >= 1) & (p.n + levels <= MaxDepth), 20);
  assert((whole > 0) & (whole < Cap) & (inner >= 1), 21);
  oldN := p.n;
  for i := 1 to levels do Push(p, 0, false) end;
  p.mul := short(whole); p.stride := inner;
  assert((p.n = oldN + levels) & (p.mul = whole), 60)
end Squeeze;

(*@ purpose: Обойти значение типа t по пути p: каждую тройку сосчитать в p.count и, если
      emit, вывести (Triple); массивы в начале пути сжимаются, если так дешевле (Cost).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & (p.n >= 0) & (p.n <= MaxDepth)
    variant: t
    modifies: g.glob^, p
    example: для record a: P; b: array 4 of P end -- две тройки: (a, 1, 8) и (b, 4, 8)
*)
procedure Walk(g: IrCtx.Gen; t: integer; var p: Path; emit: boolean);
  var k, i, inner, levels: integer; whole: longint;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & (p.n >= 0) & (p.n <= MaxDepth), 21);
  k := Types.Kind(g.c.types, t);
  if ~HasPtr(g, t) then
  elsif k = Types.KPointer then inc(p.count); if emit then Triple(g, p) end
  elsif k = Types.KRecord then
    for i := 0 to Types.MemberCount(g.c.types, t) - 1 do
      Push(p, i, true); Walk(g, Types.MemberType(g.c.types, t, i), p, emit); dec(p.n)
    end
  elsif p.mul > 0 then
    for i := 0 to Types.Len(g.c.types, t) - 1 do
      Push(p, i, false); Walk(g, Types.Base(g.c.types, t), p, emit); dec(p.n)
    end
  else
    whole := Nest(g, t, inner, levels);
    if (whole > 0) & (Cost(g, inner, true) <= Cost(g, t, false)) then
      Squeeze(p, whole, inner, levels); Walk(g, inner, p, emit);
      p.mul := 0; p.n := p.n - levels
    else
      for i := 0 to Types.Len(g.c.types, t) - 1 do
        Push(p, i, false); Walk(g, Types.Base(g.c.types, t), p, emit); dec(p.n)
      end
    end
  end
end Walk;

(*@ purpose: Вывести в g.glob описатель @okc.gc.t типа t (у него есть указатели).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & HasPtr(g, Elem(g, t))
    modifies: g.glob^
    example: @okc.gc.7 = internal constant { i64, i64, i64, [1 x [3 x i64]] } { ... }
*)
procedure Define(g: IrCtx.Gen; t: integer);
  var b: IrBuf.Buf; p: Path;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & HasPtr(g, Elem(g, t)), 21);
  b := g.glob; p.elem := Elem(g, t);
  p.n := 0; p.mul := 0; p.stride := 0; p.count := 0; p.first := true;
  Walk(g, p.elem, p, false);
  IrBuf.Str(b, "@okc.gc."); IrBuf.Int(b, t);
  IrBuf.Str(b, " = internal constant { i64, i64, i64, ["); IrBuf.Int(b, p.count);
  IrBuf.Str(b, " x [3 x i64]] } { i64 ptrtoint (ptr getelementptr (");
  IrType.Mem(b, g.c.types, p.elem); IrBuf.Str(b, ", ptr null, i64 1) to i64), i64 ");
  IrBuf.Int(b, 8 * IrType.OpenDims(g.c.types, t)); IrBuf.Str(b, ", i64 ");
  IrBuf.Int(b, p.count); IrBuf.Str(b, ", ["); IrBuf.Int(b, p.count);
  IrBuf.Str(b, " x [3 x i64]] [");
  p.count := 0; Walk(g, p.elem, p, true);
  IrBuf.Str(b, "] }"); IrBuf.Ln(b)
end Define;

(*@ purpose: Дописать в b описатель типа t для сборщика: @okc.gc.t (выводится при первом
      использовании) или null, если в элементе t нет указателей.
    pre 20: (g # nil) & (g.c # nil) & (b # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    pre 22: g.ndescs < IrCtx.MaxDescs
    modifies: g^, g.glob^, b^
    example: new(p) для p: pointer to R -- ptr @okc.gc.12
*)
procedure Desc*(g: IrCtx.Gen; b: IrBuf.Buf; t: integer);
  var k: integer; found: boolean;
begin
  assert((g # nil) & (g.c # nil) & (b # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  assert(g.ndescs < IrCtx.MaxDescs, 22);
  if HasPtr(g, Elem(g, t)) then
    found := false;
    (*@ invariant -: found -- t среди описателей 0 .. k - 1
        variant: g.ndescs - k
    *)
    for k := 0 to g.ndescs - 1 do found := found or (g.descs[k] = t) end;
    if ~found then g.descs[g.ndescs] := t; inc(g.ndescs); Define(g, t) end;
    IrBuf.Str(b, "@okc.gc."); IrBuf.Int(b, t)
  else IrBuf.Str(b, "null")
  end
end Desc;

(*@ purpose: Внести переменную %v.o типа t (count элементов: временное i64; 0 -- один) в
      тройки кадра теневого стека, если в ней есть указатели.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (t >= 1) & (t < Types.Count(g.c.types)) & (count >= 0)
    modifies: g^, g.out^, g.glob^
    example: var q: P -- store ptr %v.7, ...; store ptr @okc.gc.5, ...; store i64 1, ...
*)
procedure Var*(g: IrCtx.Gen; o, t, count: integer);
  var a, base: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (t >= 1) & (t < Types.Count(g.c.types)) & (count >= 0), 21);
  if g.gcOn & (g.held = nil) & HasPtr(g, Elem(g, t)) then
    base := 4 + 3 * g.gcVars; inc(g.gcVars);
    a := IrCtx.Temp(g);
    IrCtx.Def(g, a); IrCtx.S(g, "getelementptr i64, ptr %gc.frame, i64 "); IrCtx.I(g, base);
    IrCtx.Ln(g);
    IrCtx.Ins(g, "store ptr %v."); IrCtx.I(g, o); IrCtx.S(g, ", ptr "); IrCtx.T(g, a); IrCtx.Ln(g);
    a := IrCtx.Temp(g);
    IrCtx.Def(g, a); IrCtx.S(g, "getelementptr i64, ptr %gc.frame, i64 "); IrCtx.I(g, base + 1);
    IrCtx.Ln(g);
    IrCtx.Ins(g, "store ptr "); Desc(g, g.out, t); IrCtx.S(g, ", ptr "); IrCtx.T(g, a); IrCtx.Ln(g);
    a := IrCtx.Temp(g);
    IrCtx.Def(g, a); IrCtx.S(g, "getelementptr i64, ptr %gc.frame, i64 "); IrCtx.I(g, base + 2);
    IrCtx.Ln(g);
    IrCtx.Ins(g, "store i64 ");
    if count = 0 then IrCtx.I(g, 1) else IrCtx.T(g, count) end;
    IrCtx.S(g, ", ptr "); IrCtx.T(g, a); IrCtx.Ln(g)
  end
end Var;

(*@ purpose: Сохранить значение v типа t в ячейку кадра (IrCtx.Spill), если это указатель
      для сборщика.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (v >= 1) & (v <= g.temps)
    modifies: g^, g.out^
    example: Keep(g, результат вызова функции с результатом P, P)
*)
procedure Keep*(g: IrCtx.Gen; v, t: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((v >= 1) & (v <= g.temps), 21);
  if IsPtr(g, t) then IrCtx.Spill(g, v) end
end Keep;

end IrGc.
