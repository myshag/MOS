(*@ module: IrBuiltin
    kind: lib
    purpose: Встроенные процедуры и функции в IR по уже вычисленным аргументам.
    note: Аргументы приходят местами (IrLoc.Loc): у new, inc, dec, incl, excl, copy и len --
      места переменных, у остальных -- значения (val, ty). Константные аргументы (код assert,
      halt, размерность len) читаются из семантики узлов вызова n. Функции с константным
      результатом свёрнуты проверкой и сюда не попадают (кроме max и min вещественных типов).
*)
module IrBuiltin;

import Ast, IrCtx, IrLinear, IrLoc, IrOps, Predef, Types;

const
  MaxReal = "0x47EFFFFFE0000000";        (* наибольшее real в записи double *)
  MaxLongReal = "0x7FEFFFFFFFFFFFFF";

(*@ purpose: Аргумент k встроенной id передаётся местом (переменная), а не значением.
    modifies: -
    example: IsPlace(Predef.BInc, 0) = true; IsPlace(Predef.BInc, 1) = false
*)
procedure IsPlace*(id, k: integer): boolean;
  var result: boolean;
begin
  result := (id = Predef.BCopy) or (k = 0) & ((id = Predef.BNew) or (id = Predef.BDispose)
    or (id = Predef.BInc)
    or (id = Predef.BDec) or (id = Predef.BIncl) or (id = Predef.BExcl) or (id = Predef.BLen));
  return result
end IsPlace;

(*@ purpose: Аргументы встроенной id -- имена типов (у них нет значения).
    modifies: -
    example: IsTypeArg(Predef.BMax) = true
*)
procedure IsTypeArg*(id: integer): boolean;
  var result: boolean;
begin
  result := (id = Predef.BMax) or (id = Predef.BMin);
  return result
end IsTypeArg;

(*@ purpose: Узел i-го аргумента вызова n.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (i >= 0)
    modifies: -
    example: ArgNode(g, n, 1) -- второй аргумент
*)
procedure ArgNode(g: IrCtx.Gen; n, i: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (i >= 0), 21);
  result := Ast.Child(g.c.tree, n, 1);
  (*@ invariant -: result -- аргумент номер (исходное i) - i
      variant: i
  *)
  while (i > 0) & (result # Ast.NoNode) do result := Ast.Next(g.c.tree, result); dec(i) end;
  return result
end ArgNode;

(*@ purpose: Значение константного аргумента i вызова n (deflt, если его нет).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (i >= 0)
    modifies: -
    example: для assert(x, 20) и i = 1 -- 20
*)
procedure ConstArg(g: IrCtx.Gen; n, i: integer; deflt: longint): longint;
  var result: longint; a: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (i >= 0), 21);
  a := ArgNode(g, n, i);
  result := deflt;
  if (a # Ast.NoNode) & IrCtx.IsConst(g, a) then result := IrCtx.Value(g, a) end;
  return result
end ConstArg;

(*@ purpose: assert(cond[, code]): ловушка 1 с кодом, если cond ложно.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (cond >= 1)
    modifies: g^, g.out^
    example: assert(x > 0, 20)
*)
procedure Assert(g: IrCtx.Gen; n, cond: integer);
  var yes, no: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (cond >= 1), 21);
  yes := IrCtx.Label(g); no := IrCtx.Label(g);
  IrCtx.CondBr(g, cond, yes, no);
  IrCtx.Place(g, no);
  IrCtx.Trap(g, IrCtx.TrapAssert, short(ConstArg(g, n, 1, 0)), IrCtx.Line(g, n));
  IrCtx.Place(g, yes)
end Assert;

(*@ purpose: new(p[, len0, ...]): выделить память и записать адрес в место p; у открытого
      массива -- заголовок с длинами (отрицательная длина -- ловушка индекса); линейный
      указатель -- в обменной куче (okc_xnew), проверяемое место должно быть пусто.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (count >= 1) & (count <= len(args))
    pre 22: Types.Kind(g.c.types, args[0].ty) = Types.KPointer
    modifies: g^, g.out^
    example: new(v, 10) для v: pointer to array of integer
*)
procedure New(g: IrCtx.Gen; n: integer; var args: array of IrLoc.Loc; count: integer);
  var bt, bytes, k, w, ok, prev, p, q: integer; data: IrLoc.Loc; isLinear: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (count >= 1) & (count <= len(args)), 21);
  assert(Types.Kind(g.c.types, args[0].ty) = Types.KPointer, 22);
  bt := Types.Base(g.c.types, args[0].ty);
  IrLoc.Clear(data); data.ty := bt; data.dims := count - 1;
  for k := 1 to count - 1 do
    w := IrCtx.Wide(g, args[k].val, args[k].ty);
    ok := IrCtx.Temp(g);
    IrCtx.Def(g, ok); IrCtx.S(g, "icmp sge i64 "); IrCtx.T(g, w); IrCtx.S(g, ", 0"); IrCtx.Ln(g);
    IrCtx.Check(g, ok, IrCtx.TrapIndex, IrCtx.Line(g, n));
    data.lens[k - 1] := w
  end;
  bytes := IrLoc.Bytes(g, data);
  if count > 1 then
    prev := bytes; bytes := IrCtx.Temp(g);
    IrCtx.Def(g, bytes); IrCtx.S(g, "add i64 "); IrCtx.T(g, prev); IrCtx.S(g, ", ");
    IrCtx.I(g, 8 * (count - 1)); IrCtx.Ln(g)
  end;
  p := IrCtx.Temp(g); isLinear := IrLinear.IsPtr(g, args[0].ty);
  IrCtx.Def(g, p);
  if isLinear then IrCtx.S(g, "call ptr @okc_xnew(i64 ") else IrCtx.S(g, "call ptr @okc_new(i64 ")
  end;
  IrCtx.T(g, bytes); IrCtx.S(g, ")"); IrCtx.Ln(g);
  for k := 1 to count - 1 do
    q := IrCtx.Temp(g);
    IrCtx.Def(g, q); IrCtx.S(g, "getelementptr i64, ptr "); IrCtx.T(g, p); IrCtx.S(g, ", i64 ");
    IrCtx.I(g, k - 1); IrCtx.Ln(g);
    IrCtx.Ins(g, "store i64 "); IrCtx.T(g, data.lens[k - 1]); IrCtx.S(g, ", ptr ");
    IrCtx.T(g, q); IrCtx.Ln(g)
  end;
  if isLinear then
    IrLinear.Put(g, args[0], p, ~IrLinear.Tracked(g, Ast.Child(g.c.tree, n, 1)), IrCtx.Line(g, n))
  else IrLoc.Store(g, args[0], p)
  end
end New;

(*@ purpose: dispose(p): освободить объект места args[0] со всем, чем он владеет, записать nil.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (count = 1) & (count <= len(args)) & IrLinear.IsPtr(g, args[0].ty)
    modifies: g^, g.out^
    example: dispose(l) -- call @okc.free.T, store null
*)
procedure Dispose(g: IrCtx.Gen; var args: array of IrLoc.Loc; count: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((count = 1) & (count <= len(args)) & IrLinear.IsPtr(g, args[0].ty), 21);
  IrLinear.Free(g, IrLoc.Load(g, args[0]), args[0].ty, false);
  IrLoc.Store(g, args[0], IrCtx.Const(g, args[0].ty, 0))
end Dispose;

(*@ purpose: inc или dec (isDec) места args[0] на args[1] (или на 1).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (count >= 1) & (count <= 2) & (count <= len(args))
    modifies: g^, g.out^
    example: inc(i, 2)
*)
procedure IncDec(g: IrCtx.Gen; var args: array of IrLoc.Loc; count: integer; isDec: boolean);
  var v, d, r: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((count >= 1) & (count <= 2) & (count <= len(args)), 21);
  v := IrLoc.Load(g, args[0]);
  if count = 2 then d := IrOps.Convert(g, args[1].val, args[1].ty, args[0].ty)
  else d := IrCtx.Const(g, args[0].ty, 1)
  end;
  r := IrCtx.Temp(g);
  IrCtx.Def(g, r);
  if isDec then IrCtx.S(g, "sub ") else IrCtx.S(g, "add ") end;
  IrCtx.V(g, args[0].ty); IrCtx.S(g, " "); IrCtx.T(g, v); IrCtx.S(g, ", "); IrCtx.T(g, d);
  IrCtx.Ln(g);
  IrLoc.Store(g, args[0], r)
end IncDec;

(*@ purpose: Множество {x} для целого x типа t (i32).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: x >= 1
    post 60: result = g.temps
    modifies: g^, g.out^
    example: Single(g, 3, Types.TInt) -- {3}
*)
procedure Single*(g: IrCtx.Gen; x, t: integer): integer;
  var result, w: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(x >= 1, 21);
  w := IrOps.Convert(g, x, t, Types.TInt);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "call i32 @okc.range(i32 "); IrCtx.T(g, w); IrCtx.S(g, ", i32 ");
  IrCtx.T(g, w); IrCtx.S(g, ")"); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Single;

(*@ purpose: incl или excl (isExcl) элемента args[1] в множество-место args[0].
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (count = 2) & (count <= len(args))
    modifies: g^, g.out^
    example: incl(s, 3)
*)
procedure InclExcl(g: IrCtx.Gen; var args: array of IrLoc.Loc; count: integer; isExcl: boolean);
  var s, e, r: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((count = 2) & (count <= len(args)), 21);
  s := IrLoc.Load(g, args[0]);
  e := Single(g, args[1].val, args[1].ty);
  if isExcl then
    r := IrCtx.Temp(g);
    IrCtx.Def(g, r); IrCtx.S(g, "xor i32 "); IrCtx.T(g, e); IrCtx.S(g, ", -1"); IrCtx.Ln(g);
    e := r
  end;
  r := IrCtx.Temp(g);
  IrCtx.Def(g, r);
  if isExcl then IrCtx.S(g, "and i32 ") else IrCtx.S(g, "or i32 ") end;
  IrCtx.T(g, s); IrCtx.S(g, ", "); IrCtx.T(g, e); IrCtx.Ln(g);
  IrLoc.Store(g, args[0], r)
end InclExcl;

(*@ purpose: copy(src, dst) через okc.copy (ловушка, если строка не помещается).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (count = 2) & (count <= len(args))
    modifies: g^, g.out^
    example: copy("abc", s)
*)
procedure Copy(g: IrCtx.Gen; n: integer; var args: array of IrLoc.Loc; count: integer);
  var ns, nd: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (count = 2) & (count <= len(args)), 21);
  ns := IrLoc.Len(g, args[0], 0); nd := IrLoc.Len(g, args[1], 0);
  IrCtx.Ins(g, "call void @okc.copy(ptr "); IrCtx.T(g, args[0].addr); IrCtx.S(g, ", i64 ");
  IrCtx.T(g, ns); IrCtx.S(g, ", ptr "); IrCtx.T(g, args[1].addr); IrCtx.S(g, ", i64 ");
  IrCtx.T(g, nd); IrCtx.S(g, ", ptr @"); IrCtx.S(g, 22X); IrCtx.S(g, g.modName);
  IrCtx.S(g, ".%name"); IrCtx.S(g, 22X); IrCtx.S(g, ", i32 "); IrCtx.I(g, IrCtx.Line(g, n));
  IrCtx.S(g, ")"); IrCtx.Ln(g)
end Copy;

(*@ purpose: Дописать "%t.r = text" и вернуть r.
    pre 20: g # nil
    post 60: result = g.temps
    modifies: g^, g.out^
*)
procedure Op(g: IrCtx.Gen; text: array of char): integer;
  var result: integer;
begin
  assert(g # nil, 20);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, text);
  assert(result = g.temps, 60);
  return result
end Op;

(*@ purpose: abs(x) для x типа t.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (x >= 1) & (t >= 1)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: abs(-3) = 3; abs(min(integer)) = min(integer)
*)
procedure Abs(g: IrCtx.Gen; x, t: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((x >= 1) & (t >= 1), 21);
  result := Op(g, "call "); IrCtx.V(g, t);
  if (t = Types.TInt) or (t = Types.TLong) then
    IrCtx.S(g, " @llvm.abs."); IrCtx.V(g, t); IrCtx.S(g, "("); IrCtx.V(g, t); IrCtx.S(g, " ");
    IrCtx.T(g, x); IrCtx.S(g, ", i1 false)")
  else
    IrCtx.S(g, " @llvm.fabs.");
    if t = Types.TReal then IrCtx.S(g, "f32") else IrCtx.S(g, "f64") end;
    IrCtx.S(g, "("); IrCtx.V(g, t); IrCtx.S(g, " "); IrCtx.T(g, x); IrCtx.S(g, ")")
  end;
  IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Abs;

(*@ purpose: cap(c): строчная латинская буква -- прописная, остальное без изменений.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: x >= 1
    post 60: result = g.temps
    modifies: g^, g.out^
    example: cap("a") = "A"
*)
procedure Cap(g: IrCtx.Gen; x: integer): integer;
  var result, d, lo, up: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(x >= 1, 21);
  d := Op(g, "sub i8 "); IrCtx.T(g, x); IrCtx.S(g, ", 97"); IrCtx.Ln(g);
  lo := Op(g, "icmp ult i8 "); IrCtx.T(g, d); IrCtx.S(g, ", 26"); IrCtx.Ln(g);
  up := Op(g, "sub i8 "); IrCtx.T(g, x); IrCtx.S(g, ", 32"); IrCtx.Ln(g);
  result := Op(g, "select i1 "); IrCtx.T(g, lo); IrCtx.S(g, ", i8 "); IrCtx.T(g, up);
  IrCtx.S(g, ", i8 "); IrCtx.T(g, x); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Cap;

(*@ purpose: entier(x): наибольшее целое не больше x (longint); вне диапазона -- насыщение.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (x >= 1) & ((t = Types.TReal) or (t = Types.TLongReal))
    post 60: result = g.temps
    modifies: g^, g.out^
    example: entier(-1.5) = -2
*)
procedure Entier(g: IrCtx.Gen; x, t: integer): integer;
  var result, f: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((x >= 1) & ((t = Types.TReal) or (t = Types.TLongReal)), 21);
  if t = Types.TReal then
    f := Op(g, "call float @llvm.floor.f32(float "); IrCtx.T(g, x); IrCtx.S(g, ")"); IrCtx.Ln(g);
    result := Op(g, "call i64 @llvm.fptosi.sat.i64.f32(float ")
  else
    f := Op(g, "call double @llvm.floor.f64(double "); IrCtx.T(g, x); IrCtx.S(g, ")"); IrCtx.Ln(g);
    result := Op(g, "call i64 @llvm.fptosi.sat.i64.f64(double ")
  end;
  IrCtx.T(g, f); IrCtx.S(g, ")"); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Entier;

(*@ purpose: Функция из одного значения x типа t с результатом типа rt: abs, cap, chr, ord,
      entier, long, short, odd.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (x >= 1) & (t >= 1) & (rt >= 1)
    post 60: (result >= 1) & (result <= g.temps)
    modifies: g^, g.out^
    example: ord("A") -- zext i8 к i32
*)
procedure Unary(g: IrCtx.Gen; id, x, t, rt: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((x >= 1) & (t >= 1) & (rt >= 1), 21);
  if id = Predef.BAbs then result := Abs(g, x, t)
  elsif id = Predef.BCap then result := Cap(g, x)
  elsif id = Predef.BChr then
    result := Op(g, "trunc i32 "); IrCtx.T(g, x); IrCtx.S(g, " to i8"); IrCtx.Ln(g)
  elsif id = Predef.BOrd then
    result := Op(g, "zext i8 "); IrCtx.T(g, x); IrCtx.S(g, " to i32"); IrCtx.Ln(g)
  elsif id = Predef.BEntier then result := Entier(g, x, t)
  elsif id = Predef.BOdd then
    result := Op(g, "trunc "); IrCtx.V(g, t); IrCtx.S(g, " "); IrCtx.T(g, x); IrCtx.S(g, " to i1");
    IrCtx.Ln(g)
  else result := IrOps.Convert(g, x, t, rt)
  end;
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end Unary;

(*@ purpose: Вызов встроенной id (узел вызова n) с аргументами args[0..count); результат --
      временное значение функции или 0 у процедуры.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (id >= 1) & (id <= Predef.MaxBuiltin)
    pre 22: (count >= 0) & (count <= len(args))
    pre 23: (id # Predef.BChannel) & (id # Predef.BSend) & (id < Predef.BReceive)
    modifies: g^, g.out^
    example: Emit(g, Predef.BInc, n, args, 1) -- inc(i)
*)
procedure Emit*(g: IrCtx.Gen; id, n: integer; var args: array of IrLoc.Loc;
    count: integer): integer;
  var result, rt: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (id >= 1) & (id <= Predef.MaxBuiltin), 21);
  assert((count >= 0) & (count <= len(args)), 22);
  assert((id # Predef.BChannel) & (id # Predef.BSend) & (id < Predef.BReceive), 23);
  result := 0; rt := IrCtx.TypeOf(g, n);
  if id = Predef.BAssert then Assert(g, n, args[0].val)
  elsif id = Predef.BHalt then
    IrCtx.Ins(g, "call void @okc_halt(i32 "); IrCtx.I(g, ConstArg(g, n, 0, 0)); IrCtx.S(g, ")");
    IrCtx.Ln(g); IrCtx.Ins(g, "unreachable"); IrCtx.Ln(g); IrCtx.Term(g)
  elsif id = Predef.BNew then New(g, n, args, count)
  elsif id = Predef.BDispose then Dispose(g, args, count)
  elsif (id = Predef.BInc) or (id = Predef.BDec) then IncDec(g, args, count, id = Predef.BDec)
  elsif (id = Predef.BIncl) or (id = Predef.BExcl) then InclExcl(g, args, count, id = Predef.BExcl)
  elsif id = Predef.BCopy then Copy(g, n, args, count)
  elsif id = Predef.BLen then
    result := IrLoc.Len(g, args[0], short(ConstArg(g, n, 1, 0)));
    if rt = Types.TInt then result := IrOps.Convert(g, result, Types.TLong, Types.TInt) end
  elsif id = Predef.BAsh then
    result := Op(g, "call i32 @okc.ash.i32(i32 "); IrCtx.T(g, args[0].val); IrCtx.S(g, ", i32 ");
    IrCtx.T(g, args[1].val); IrCtx.S(g, ")"); IrCtx.Ln(g)
  elsif (id = Predef.BMax) or (id = Predef.BMin) then
    result := Op(g, "bitcast "); IrCtx.V(g, rt); IrCtx.S(g, " ");
    if id = Predef.BMin then IrCtx.S(g, "-") end;
    if rt = Types.TReal then IrCtx.S(g, MaxReal) else IrCtx.S(g, MaxLongReal) end;
    IrCtx.S(g, " to "); IrCtx.V(g, rt); IrCtx.Ln(g)
  else result := Unary(g, id, args[0].val, args[0].ty, rt)
  end;
  return result
end Emit;

end IrBuiltin.
