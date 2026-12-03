(*@ module: IrLayout
    kind: lib
    purpose: Описатели для рантайма: раскладка ссылок объекта обменной кучи и описатель
      контракта (docs/IR.md, раздел 3).
    note: Раскладка линейного указателя T -- переменная @okc.layout.T = { кэш рантайма,
      размер элемента, байты заголовка длин, число линейных указателей, число концов
      каналов, смещения }: объект -- заголовок длин (у открытого массива) и элементы; в
      каждом элементе по смещениям лежат сначала линейные указатели, затем концы каналов.
      Смещения -- константные выражения getelementptr от null, поэтому совпадают с
      раскладкой LLVM. Рантайм копирует раскладку в свою таблицу и по ней освобождает
      объекты и меняет их владельца, не зная типов программы. Описатель контракта P (тип
      номер c) -- @okc.contract.c = { число состояний, число сообщений, @okc.cnext.c,
      отпечаток }: таблица переходов next[s * число сообщений + m] (целевое состояние + 1
      или 0) и отпечаток N-7 -- свёртка строения автомата и типов сообщений без имён. Номер
      сообщения -- его порядок среди сообщений контракта, номер состояния -- порядок среди
      состояний; состояние 0 -- начальное. Описатели выводятся в g.glob при первом
      использовании, по одному на программу (g.layouts, g.contracts).
*)
module IrLayout;

import IrBuf, IrCtx, IrType, TypeRel, Types;

const
  MaxDepth = 16;     (* глубина вложенности записей и массивов в элементе *)
  SigDepth* = 4;     (* глубина указателей и контрактов в отпечатке *)
  P1 = 2147483647; P2 = 2147483629;   (* модули двух половин отпечатка *)

type
  (* путь от начала элемента к ссылке: индексы полей (rec) и элементов массивов *)
  Path = record
    elem, n, count: integer;
    first: boolean;
    idx: array MaxDepth of integer;
    rec: array MaxDepth of boolean
  end;
  (* отпечаток: две полиномиальные свёртки по простым модулям *)
  Print* = record a, b: longint end;

(*@ purpose: Тип t -- конец канала.
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для client of P -- истина
*)
procedure IsEnd(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := (t > Types.NoType) & (t < Types.Count(g.c.types))
    & (Types.Kind(g.c.types, t) = Types.KEndpoint);
  return result
end IsEnd;

(*@ purpose: Дописать в g.glob смещение ссылки по пути p от начала элемента p.elem.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (p.elem >= 1) & (p.n >= 0) & (p.n <= MaxDepth)
    modifies: g.glob^, p
    example: i32 ptrtoint (ptr getelementptr (%T.5, ptr null, i64 0, i32 1) to i32)
*)
procedure Entry(g: IrCtx.Gen; var p: Path);
  var b: IrBuf.Buf; k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((p.elem >= 1) & (p.n >= 0) & (p.n <= MaxDepth), 21);
  b := g.glob;
  if ~p.first then IrBuf.Str(b, ", ") end;
  p.first := false;
  if p.n = 0 then IrBuf.Str(b, "i32 0")
  else
    IrBuf.Str(b, "i32 ptrtoint (ptr getelementptr (");
    IrType.Mem(b, g.c.types, p.elem); IrBuf.Str(b, ", ptr null, i64 0");
    for k := 0 to p.n - 1 do
      if p.rec[k] then IrBuf.Str(b, ", i32 ") else IrBuf.Str(b, ", i64 ") end;
      IrBuf.Int(b, p.idx[k])
    end;
    IrBuf.Str(b, ") to i32)")
  end
end Entry;

(*@ purpose: Обойти значение типа t по пути p: каждую ссылку нужного вида (концы каналов,
      если ends, иначе линейные указатели) сосчитать в p.count и, если emit, вывести.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & (p.n >= 0) & (p.n <= MaxDepth)
    variant: MaxDepth - p.n
    modifies: g.glob^, p
    example: для record a: Line; b: array 2 of Line end -- три ссылки
*)
procedure Refs(g: IrCtx.Gen; t: integer; var p: Path; ends, emit: boolean);
  var k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & (p.n >= 0) & (p.n <= MaxDepth), 21);
  if ~TypeRel.IsLinear(g.c.types, t) then (* ссылок нет *)
  elsif IsEnd(g, t) or (Types.Kind(g.c.types, t) = Types.KPointer) then
    if IsEnd(g, t) = ends then
      inc(p.count);
      if emit then Entry(g, p) end
    end
  elsif p.n < MaxDepth then
    if Types.Kind(g.c.types, t) = Types.KRecord then
      for k := 0 to Types.MemberCount(g.c.types, t) - 1 do
        p.idx[p.n] := k; p.rec[p.n] := true; inc(p.n);
        Refs(g, Types.MemberType(g.c.types, t, k), p, ends, emit); dec(p.n)
      end
    elsif Types.Kind(g.c.types, t) = Types.KArray then
      for k := 0 to Types.Len(g.c.types, t) - 1 do
        p.idx[p.n] := k; p.rec[p.n] := false; inc(p.n);
        Refs(g, Types.Base(g.c.types, t), p, ends, emit); dec(p.n)
      end
    end
  end
end Refs;

(*@ purpose: Вывести в g.glob раскладку @okc.layout.t линейного указателя t.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (Types.Kind(g.c.types, t) = Types.KPointer)
    modifies: g.glob^
    example: @okc.layout.7 = internal global { i32, i32, i32, i32, i32, [1 x i32] } ...
*)
procedure Define(g: IrCtx.Gen; t: integer);
  var b: IrBuf.Buf; dims, np, ne: integer; p: Path;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (Types.Kind(g.c.types, t) = Types.KPointer), 21);
  b := g.glob; p.elem := Types.Base(g.c.types, t); dims := 0;
  (*@ invariant -: снято dims открытых размерностей
      variant: Types.Count(g.c.types) - dims
  *)
  while IrType.IsOpen(g.c.types, p.elem) do p.elem := Types.Base(g.c.types, p.elem); inc(dims) end;
  p.n := 0; p.count := 0; Refs(g, p.elem, p, false, false); np := p.count;
  p.count := 0; Refs(g, p.elem, p, true, false); ne := p.count;
  IrBuf.Str(b, "@okc.layout."); IrBuf.Int(b, t);
  IrBuf.Str(b, " = internal global { i32, i32, i32, i32, i32, ["); IrBuf.Int(b, np + ne);
  IrBuf.Str(b, " x i32] } { i32 0, i32 ptrtoint (ptr getelementptr (");
  IrType.Mem(b, g.c.types, p.elem); IrBuf.Str(b, ", ptr null, i64 1) to i32), i32 ");
  IrBuf.Int(b, 8 * dims); IrBuf.Str(b, ", i32 "); IrBuf.Int(b, np); IrBuf.Str(b, ", i32 ");
  IrBuf.Int(b, ne); IrBuf.Str(b, ", ["); IrBuf.Int(b, np + ne); IrBuf.Str(b, " x i32] ");
  if np + ne = 0 then IrBuf.Str(b, "zeroinitializer")
  else
    IrBuf.Char(b, "["); p.first := true;
    Refs(g, p.elem, p, false, true); Refs(g, p.elem, p, true, true);
    IrBuf.Char(b, "]")
  end;
  IrBuf.Str(b, " }"); IrBuf.Ln(b)
end Define;

(*@ purpose: Обеспечить раскладку @okc.layout.t линейного указателя t в программе.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (Types.Kind(g.c.types, t) = Types.KPointer)
    pre 22: g.nlayouts < IrCtx.MaxLayouts
    modifies: g^, g.glob^
    example: new(l) для l: Line -- раскладка Line
*)
procedure Layout*(g: IrCtx.Gen; t: integer);
  var k: integer; found: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (Types.Kind(g.c.types, t) = Types.KPointer), 21);
  assert(g.nlayouts < IrCtx.MaxLayouts, 22);
  found := false;
  (*@ invariant -: found -- t среди раскладок 0 .. k - 1
      variant: g.nlayouts - k
  *)
  for k := 0 to g.nlayouts - 1 do found := found or (g.layouts[k] = t) end;
  if ~found then g.layouts[g.nlayouts] := t; inc(g.nlayouts); Define(g, t) end
end Layout;

(*@ purpose: Номер сообщения типа ty в контракте ct; -1, если его там нет.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract)
    post 60: result >= -1
    modifies: -
    example: для client GetReq; server GetRep и ty = GetRep результат 1
*)
procedure MsgIndex*(g: IrCtx.Gen; ct, ty: integer): integer;
  var result, i, k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract), 21);
  result := -1; i := 0; k := 0;
  (*@ invariant -: среди сообщений 0 .. k - 1 нет ty, если result < 0
      variant: Types.MemberCount(g.c.types, ct) - i
  *)
  while (result < 0) & (i < Types.MemberCount(g.c.types, ct))
      & (Types.MemberFlag(g.c.types, ct, i) <= Types.MServer) do
    if Types.MemberType(g.c.types, ct, i) = ty then result := k end;
    inc(i); inc(k)
  end;
  assert(result >= -1, 60);
  return result
end MsgIndex;

(*@ purpose: Число членов контракта ct с флагом из [lo, hi].
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract)
    post 60: result >= 0
    modifies: -
    example: Count(g, ct, Types.MClient, Types.MServer) -- число сообщений
*)
procedure Count(g: IrCtx.Gen; ct, lo, hi: integer): integer;
  var result, i, f: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract), 21);
  result := 0;
  (*@ invariant -: result -- подходящие члены 0 .. i - 1
      variant: Types.MemberCount(g.c.types, ct) - i
  *)
  for i := 0 to Types.MemberCount(g.c.types, ct) - 1 do
    f := Types.MemberFlag(g.c.types, ct, i);
    if (f >= lo) & (f <= hi) then inc(result) end
  end;
  assert(result >= 0, 60);
  return result
end Count;

(*@ purpose: Целевое состояние + 1 перехода из состояния s по сообщению m контракта ct или 0.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract) & (s >= 0) & (m >= 0)
    post 60: result >= 0
    modifies: -
    example: для Ready: GetReq -> Busy, s = 0, m = 0 результат 2
*)
procedure Next(g: IrCtx.Gen; ct, s, m: integer): integer;
  var result, i, cur, f: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract) & (s >= 0) & (m >= 0), 21);
  result := 0; cur := -1;
  (*@ invariant -: cur -- номер состояния, к которому относятся члены до i
      variant: Types.MemberCount(g.c.types, ct) - i
  *)
  for i := 0 to Types.MemberCount(g.c.types, ct) - 1 do
    f := Types.MemberFlag(g.c.types, ct, i);
    if (f = Types.MState) or (f = Types.MRest) then inc(cur)
    elsif (f = Types.MTrans) & (cur = s)
        & (MsgIndex(g, ct, Types.MemberType(g.c.types, ct, i)) = m) then
      result := Types.MemberName(g.c.types, ct, i) + 1
    end
  end;
  assert(result >= 0, 60);
  return result
end Next;

(*@ purpose: Начальное значение отпечатка.
    modifies: h
    example: Init(h); Mix(h, 3); Seal(h)
*)
procedure Init*(var h: Print);
begin
  h.a := 1; h.b := 1
end Init;

(*@ purpose: Отпечаток h одним положительным числом.
    pre 20: (h.a >= 0) & (h.a < P1) & (h.b >= 0) & (h.b < P2)
    post 60: result > 0
    modifies: -
    example: после Init(h) -- 2147483631
*)
procedure Seal*(h: Print): longint;
  var result: longint;
begin
  assert((h.a >= 0) & (h.a < P1) & (h.b >= 0) & (h.b < P2), 20);
  result := h.a * P2 + h.b + 1;
  assert(result > 0, 60);
  return result
end Seal;

(*@ purpose: Добавить к отпечатку h число x.
    pre 20: (h.a >= 0) & (h.a < P1) & (h.b >= 0) & (h.b < P2)
    post 60: (h.a >= 0) & (h.a < P1) & (h.b >= 0) & (h.b < P2)
    modifies: h
    example: Mix(h, 3)
*)
procedure Mix*(var h: Print; x: longint);
begin
  assert((h.a >= 0) & (h.a < P1) & (h.b >= 0) & (h.b < P2), 20);
  h.a := (h.a * 65599 + x mod P1) mod P1; h.b := (h.b * 31337 + x mod P2) mod P2;
  assert((h.a >= 0) & (h.a < P1) & (h.b >= 0) & (h.b < P2), 60)
end Mix;

(*@ purpose: Добавить к отпечатку h строение типа t (без имён); указатели и контракты --
      до глубины depth.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & (depth >= 0)
    variant: depth * Types.Count(g.c.types) + t
    modifies: h
    example: для record x: integer end -- вид записи, 1, вид integer
*)
procedure Sig*(g: IrCtx.Gen; t: integer; var h: Print; depth: integer);
  var k, f: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & (depth >= 0), 21);
  k := Types.Kind(g.c.types, t); Mix(h, k);
  if k = Types.KArray then
    Mix(h, Types.Len(g.c.types, t)); Sig(g, Types.Base(g.c.types, t), h, depth)
  elsif k = Types.KRecord then
    Mix(h, Types.MemberCount(g.c.types, t));
    for f := 0 to Types.MemberCount(g.c.types, t) - 1 do
      Sig(g, Types.MemberType(g.c.types, t, f), h, depth)
    end
  elsif (k = Types.KPointer) & (depth > 0) then Sig(g, Types.Base(g.c.types, t), h, depth - 1)
  elsif k = Types.KEndpoint then
    Mix(h, Types.Len(g.c.types, t));
    if depth > 0 then Sig(g, Types.Base(g.c.types, t), h, depth - 1) end
  elsif k = Types.KContract then
    Mix(h, Types.MemberCount(g.c.types, t));
    for f := 0 to Types.MemberCount(g.c.types, t) - 1 do
      Mix(h, Types.MemberFlag(g.c.types, t, f));
      if Types.MemberFlag(g.c.types, t, f) = Types.MTrans then
        Mix(h, MsgIndex(g, t, Types.MemberType(g.c.types, t, f)));
        Mix(h, Types.MemberName(g.c.types, t, f))
      elsif Types.MemberFlag(g.c.types, t, f) <= Types.MServer then
        Sig(g, Types.MemberType(g.c.types, t, f), h, depth)
      end
    end
  end
end Sig;

(*@ purpose: Отпечаток контракта ct (N-7): строение автомата и типов сообщений.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract)
    post 60: result > 0
    modifies: -
    example: у двух контрактов с одинаковым автоматом и сообщениями -- одно число
*)
procedure Fingerprint(g: IrCtx.Gen; ct: integer): longint;
  var result: longint; h: Print;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract), 21);
  Init(h);
  Sig(g, ct, h, SigDepth);
  result := Seal(h);
  assert(result > 0, 60);
  return result
end Fingerprint;

(*@ purpose: Вывести в g.glob описатель контракта ct (docs/IR.md): таблицу переходов и саму
      константу.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract)
    modifies: g^, g.glob^
    example: @okc.contract.12 = internal constant { i32, i32, ptr, i64 } { i32 2, i32 2, ... }
*)
procedure Describe(g: IrCtx.Gen; ct: integer);
  var nm, ns, s, m: integer; b: IrBuf.Buf;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract), 21);
  b := g.glob;
  nm := Count(g, ct, Types.MClient, Types.MServer); ns := Count(g, ct, Types.MState, Types.MRest);
  IrBuf.Str(b, "@okc.cnext."); IrBuf.Int(b, ct); IrBuf.Str(b, " = internal constant [");
  IrBuf.Int(b, ns * nm); IrBuf.Str(b, " x i32] [");
  (*@ invariant -: строки таблицы 0 .. s - 1 выписаны
      variant: ns - s
  *)
  for s := 0 to ns - 1 do
    (*@ invariant -: клетки строки s до m выписаны
        variant: nm - m
    *)
    for m := 0 to nm - 1 do
      if s + m > 0 then IrBuf.Str(b, ", ") end;
      IrBuf.Str(b, "i32 "); IrBuf.Int(b, Next(g, ct, s, m))
    end
  end;
  IrBuf.Str(b, "]"); IrBuf.Ln(b);
  IrBuf.Str(b, "@okc.contract."); IrBuf.Int(b, ct);
  IrBuf.Str(b, " = internal constant { i32, i32, ptr, i64 } { i32 "); IrBuf.Int(b, ns);
  IrBuf.Str(b, ", i32 "); IrBuf.Int(b, nm); IrBuf.Str(b, ", ptr @okc.cnext."); IrBuf.Int(b, ct);
  IrBuf.Str(b, ", i64 "); IrBuf.Int(b, Fingerprint(g, ct)); IrBuf.Str(b, " }"); IrBuf.Ln(b)
end Describe;

(*@ purpose: Обеспечить описатель контракта ct в программе (вывести при первом обращении).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract)
    pre 22: g.ncontracts < IrCtx.MaxContracts
    modifies: g^, g.glob^
    example: channel(c, s) для client of P -- описатель P
*)
procedure Contract*(g: IrCtx.Gen; ct: integer);
  var k: integer; found: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((ct >= 1) & (Types.Kind(g.c.types, ct) = Types.KContract), 21);
  assert(g.ncontracts < IrCtx.MaxContracts, 22);
  found := false;
  (*@ invariant -: found -- ct среди контрактов 0 .. k - 1
      variant: g.ncontracts - k
  *)
  for k := 0 to g.ncontracts - 1 do found := found or (g.contracts[k] = ct) end;
  if ~found then
    g.contracts[g.ncontracts] := ct; inc(g.ncontracts);
    Describe(g, ct)
  end
end Contract;

end IrLayout.
