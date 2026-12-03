(*@ module: IrExpr
    kind: lib
    purpose: Значения и места выражений в IR; вызовы процедур.
    note: Value даёт временное значение скалярного выражения (boolean -- i1), Loc -- место
      обозначения, строки или (через ячейку Slot) любого другого выражения, Call -- вызов
      процедуры или встроенной. Порядок вычисления -- слева направо. & и or вычисляются
      сокращённо через ячейку. Все рекурсивные процедуры имеют вариант n: обход спускается
      к детям узла, номера которых меньше (Ast), а Value и Loc одного узла вызывают друг
      друга не более одного раза (Loc зовёт Value только для необозначений, Value зовёт Loc
      только для обозначений).
*)
module IrExpr;

import IrBuiltin, IrCall, IrCtx, IrLit, IrLoc, IrNode, IrOps;

const
  MaxBArgs = IrLoc.MaxDims + 2;   (* наибольшее число аргументов встроенной *)

(*@ purpose: Временное значение скалярного выражения n (его типа; строка из одного знака --
      знак).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: n >= 1
    variant: n
    post 60: (result >= 1) & (result <= g.temps)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: Value(g, узел i + 1) -- %t.k = add i32 ...
*)
procedure ^ Value*(g: IrCtx.Gen; n: integer): integer;

(*@ purpose: Место выражения n: обозначение, строка (знак-константа -- строка из одного
      знака) или ячейка со значением.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: n >= 1
    variant: n
    post 60: l.addr >= 1
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^, l
    example: Loc(g, узел a[i], l) -- адрес элемента с проверкой индекса
*)
procedure ^ Loc*(g: IrCtx.Gen; n: integer; var l: IrLoc.Loc);

(*@ purpose: Значение скалярного выражения n, приведённое к типу want.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (n >= 1) & (want >= 1)
    variant: n
    post 60: (result >= 1) & (result <= g.temps)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: Scalar(g, узел i, TLong) -- sext i32 к i64
*)
procedure Scalar*(g: IrCtx.Gen; n, want: integer): integer;
  var result, t: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((n >= 1) & (want >= 1), 21);
  t := IrCtx.TypeOf(g, n);
  if IrNode.IsString(g, t) then t := IrNode.TChar end;
  result := IrOps.Convert(g, Value(g, n), t, want);
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end Scalar;

(*@ purpose: Значение вещественной константы-объекта узла n (загрузка из @.c.o).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (n >= 1) & (IrNode.Form(g, n) = IrNode.FRealConst)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: для const Pi = 3.14 -- load float, ptr @.c.o
*)
procedure RealConst(g: IrCtx.Gen; n: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((n >= 1) & (IrNode.Form(g, n) = IrNode.FRealConst), 21);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "load "); IrCtx.V(g, IrCtx.TypeOf(g, n));
  IrCtx.S(g, ", ptr @.c."); IrCtx.I(g, IrCtx.ObjOf(g, n)); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end RealConst;

(*@ purpose: Адрес процедуры, названной узлом n (значение процедурного типа).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (n >= 1) & (IrNode.Form(g, n) = IrNode.FProc)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: для P -- getelementptr i8, ptr @"M.P", i64 0
*)
procedure ProcAddr(g: IrCtx.Gen; n: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((n >= 1) & (IrNode.Form(g, n) = IrNode.FProc), 21);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "getelementptr i8, ptr ");
  IrLoc.Global(g, IrCtx.ObjOf(g, n)); IrCtx.S(g, ", i64 0"); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end ProcAddr;

(*@ purpose: Применить к месту l индексы из списка, начинающегося узлом idx (узел
      индексации n -- для строки ловушки).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (n >= 1) & (l.addr >= 1)
    variant: n
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^, l
    example: для a[i, j] -- два шага IrLoc.Index
*)
procedure Indices(g: IrCtx.Gen; n, idx: integer; var l: IrLoc.Loc);
  var w: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((n >= 1) & (l.addr >= 1), 21);
  (*@ invariant -: l -- место после индексов до idx
      variant: n - idx
  *)
  while idx # 0 do
    w := IrCtx.Wide(g, Value(g, idx), IrCtx.TypeOf(g, idx));
    IrLoc.Index(g, l, w, IrCtx.Line(g, n));
    idx := IrNode.Next(g, idx)
  end
end Indices;

(*@ purpose: Место составного обозначения n формы form (поле, элемент, разыменование);
      указатель перед выбором поля и индексацией разыменовывается неявно.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (n >= 1) & (form >= IrNode.FField) & (form <= IrNode.FDeref)
    variant: n
    post 60: l.addr >= 1
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^, l
    example: для p.x с p: pointer to record -- проверка nil и адрес поля
*)
procedure Desig(g: IrCtx.Gen; n, form: integer; var l: IrLoc.Loc);
  var line: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((n >= 1) & (form >= IrNode.FField) & (form <= IrNode.FDeref), 21);
  line := IrCtx.Line(g, n);
  Loc(g, IrNode.Child(g, n, 0), l);
  if form = IrNode.FDeref then IrLoc.Deref(g, l, line)
  else
    if IrNode.IsPointer(g, l.ty) then IrLoc.Deref(g, l, line) end;
    if form = IrNode.FField then IrLoc.Field(g, l, IrNode.FieldIndex(g, n, l.ty))
    else Indices(g, n, IrNode.Child(g, n, 1), l)
    end
  end;
  assert(l.addr >= 1, 60)
end Desig;

procedure Loc*(g: IrCtx.Gen; n: integer; var l: IrLoc.Loc);
  var form, v: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(n >= 1, 21);
  form := IrNode.Form(g, n);
  if form = IrNode.FString then IrLit.String(g, n, l)
  elsif form = IrNode.FVar then IrLoc.Var(g, IrCtx.ObjOf(g, n), l)
  elsif (form = IrNode.FConst) & IrNode.IsChar(g, IrCtx.TypeOf(g, n)) then
    IrLit.Char(g, IrCtx.Value(g, n), IrCtx.TypeOf(g, n), l)
  elsif (form >= IrNode.FField) & (form <= IrNode.FDeref) then Desig(g, n, form, l)
  else
    v := Value(g, n);
    IrLoc.Clear(l); l.ty := IrCtx.TypeOf(g, n);
    l.addr := IrCtx.Slot(g, l.ty); IrLoc.Store(g, l, v)
  end;
  assert(l.addr >= 1, 60)
end Loc;

(*@ purpose: Сокращённое вычисление a & b (isAnd) или a or b узла n через ячейку.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: n >= 1
    variant: n
    post 60: result = g.temps
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: для p # nil & p.x > 0 -- p.x вычисляется только при p # nil
*)
procedure Logic(g: IrCtx.Gen; n: integer; isAnd: boolean): integer;
  var result, v, rhs, done: integer; l: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(n >= 1, 21);
  IrLoc.Clear(l); l.ty := IrNode.TBool; l.addr := IrCtx.Slot(g, IrNode.TBool);
  v := Value(g, IrNode.Child(g, n, 0));
  IrLoc.Store(g, l, v);
  rhs := IrCtx.Label(g); done := IrCtx.Label(g);
  if isAnd then IrCtx.CondBr(g, v, rhs, done) else IrCtx.CondBr(g, v, done, rhs) end;
  IrCtx.Place(g, rhs);
  v := Value(g, IrNode.Child(g, n, 1));
  IrLoc.Store(g, l, v);
  IrCtx.Place(g, done);
  result := IrLoc.Load(g, l);
  assert(result = g.temps, 60);
  return result
end Logic;

(*@ purpose: Сравнение узла n: знаки, числа (в общем типе), строки и массивы знаков, прочие
      скаляры (boolean, множества, указатели, процедуры, nil).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: n >= 1
    variant: n
    post 60: result = g.temps
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: для s = "abc" с s: array 8 of char -- okc.strcmp
*)
procedure Relation(g: IrCtx.Gen; n: integer): integer;
  var result, a, b, ta, tb, ct, x, na, nb: integer; la, lb: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(n >= 1, 21);
  a := IrNode.Child(g, n, 0); b := IrNode.Child(g, n, 1);
  ta := IrCtx.TypeOf(g, a); tb := IrCtx.TypeOf(g, b);
  if IrNode.IsChar(g, ta) or IrNode.IsChar(g, tb) then ct := IrNode.TChar
  elsif IrNode.IsNumeric(g, ta) & IrNode.IsNumeric(g, tb) then ct := IrNode.Common(g, ta, tb)
  elsif IrNode.IsText(g, ta) & IrNode.IsText(g, tb) then ct := 0
  elsif IrNode.IsNil(g, ta) then ct := tb
  else ct := ta
  end;
  if ct = 0 then
    Loc(g, a, la); Loc(g, b, lb);
    na := IrLoc.Len(g, la, 0); nb := IrLoc.Len(g, lb, 0);
    result := IrOps.StrCompare(g, IrNode.Op(g, n), la.addr, na, lb.addr, nb)
  else
    x := Scalar(g, a, ct);
    result := IrOps.Compare(g, IrNode.Op(g, n), x, Scalar(g, b, ct), ct)
  end;
  assert(result = g.temps, 60);
  return result
end Relation;

(*@ purpose: Бинарная операция узла n.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: n >= 1
    variant: n
    post 60: (result >= 1) & (result <= g.temps)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: для i div 2 -- проверка делителя и вызов okc.div.i32
*)
procedure Binary(g: IrCtx.Gen; n: integer): integer;
  var result, a, b, op, c, rt, x: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(n >= 1, 21);
  a := IrNode.Child(g, n, 0); b := IrNode.Child(g, n, 1);
  op := IrNode.Op(g, n); c := IrNode.OpClass(op);
  if (c = IrNode.CAnd) or (c = IrNode.COr) then result := Logic(g, n, c = IrNode.CAnd)
  elsif c = IrNode.CIn then
    x := Value(g, a);
    result := IrOps.In(g, x, IrCtx.TypeOf(g, a), Value(g, b))
  elsif c = IrNode.CRel then result := Relation(g, n)
  else
    rt := IrCtx.TypeOf(g, n);
    x := Scalar(g, a, rt);
    result := IrOps.Arith(g, op, x, Scalar(g, b, rt), rt, IrCtx.Line(g, n))
  end;
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end Binary;

(*@ purpose: Значение множества узла n: объединение диапазонов элементов (okc.range).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: n >= 1
    variant: n
    post 60: (result >= 1) & (result <= g.temps)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: для {i, 3..j} -- два вызова okc.range
*)
procedure SetValue(g: IrCtx.Gen; n: integer): integer;
  var result, el, lo, hi, r: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(n >= 1, 21);
  result := IrCtx.Const(g, IrNode.TSet, 0);
  el := IrNode.Child(g, n, 0);
  (*@ invariant -: result -- объединение элементов до el
      variant: n - el
  *)
  while el # 0 do
    lo := Scalar(g, IrNode.Child(g, el, 0), IrNode.TInt); hi := lo;
    if IrNode.Child(g, el, 1) # 0 then hi := Scalar(g, IrNode.Child(g, el, 1), IrNode.TInt) end;
    r := IrCtx.Temp(g);
    IrCtx.Def(g, r); IrCtx.S(g, "call i32 @okc.range(i32 "); IrCtx.T(g, lo); IrCtx.S(g, ", i32 ");
    IrCtx.T(g, hi); IrCtx.S(g, ")"); IrCtx.Ln(g);
    lo := result; result := IrCtx.Temp(g);
    IrCtx.Def(g, result); IrCtx.S(g, "or i32 "); IrCtx.T(g, lo); IrCtx.S(g, ", "); IrCtx.T(g, r);
    IrCtx.Ln(g);
    el := IrNode.Next(g, el)
  end;
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end SetValue;

(*@ purpose: Копия строки места l в обнулённой ячейке типа ft (массив знаков фиксированной
      длины), чтобы передать её параметру-значению этого типа.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (l.addr >= 1) & (ft >= 1)
    post 60: l.addr = g.temps
    modifies: g^, g.out^, g.entry^, l
    example: P("ab") для procedure P(s: array 4 of char)
*)
procedure StrCopy(g: IrCtx.Gen; var l: IrLoc.Loc; ft: integer);
  var slot, count: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((l.addr >= 1) & (ft >= 1), 21);
  count := IrLoc.Len(g, l, 0);
  slot := IrCtx.Slot(g, ft);
  IrCtx.Ins(g, "store "); IrCtx.M(g, ft); IrCtx.S(g, " zeroinitializer, ptr "); IrCtx.T(g, slot);
  IrCtx.Ln(g);
  IrLoc.Copy(g, slot, l.addr, count);
  l.addr := IrCtx.Temp(g); l.ty := ft; l.dims := 0;
  IrCtx.Def(g, l.addr); IrCtx.S(g, "getelementptr i8, ptr "); IrCtx.T(g, slot);
  IrCtx.S(g, ", i64 0"); IrCtx.Ln(g);
  assert(l.addr = g.temps, 60)
end StrCopy;

(*@ purpose: Значение линейного указателя n с переносом: если n -- обозначение, его место
      после чтения получает nil (X-4, X-9); иначе (вызов, nil) -- просто значение.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: n >= 1
    post 60: (result >= 1) & (result <= g.temps)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: q := p -- значение p, затем в p записывается null
*)
procedure Take*(g: IrCtx.Gen; n: integer): integer;
  var result, form: integer; l: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(n >= 1, 21);
  form := IrNode.Form(g, n);
  if (form = IrNode.FVar) or (form = IrNode.FField) or (form = IrNode.FIndex) then
    Loc(g, n, l); result := IrLoc.Load(g, l);
    IrLoc.Store(g, l, IrCtx.Const(g, l.ty, 0))
  else result := Value(g, n)
  end;
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end Take;

(*@ purpose: Вызов встроенной id (узел вызова n): аргументы-места и аргументы-значения.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (n >= 1) & (id >= 1)
    variant: n
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: для inc(a[i], 2) -- место a[i] и значение 2
*)
procedure Builtin(g: IrCtx.Gen; n, id: integer): integer;
  var result, a, k: integer; args: array MaxBArgs of IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((n >= 1) & (id >= 1), 21);
  k := 0; a := IrNode.Child(g, n, 1);
  (*@ invariant -: args[0..k) -- аргументы до a
      variant: n - a
  *)
  while (a # 0) & (k < MaxBArgs) do
    if IrBuiltin.IsPlace(id, k) then Loc(g, a, args[k])
    else
      IrLoc.Clear(args[k]); args[k].ty := IrCtx.TypeOf(g, a);
      if IrBuiltin.IsMoved(id, k) then args[k].val := Take(g, a)
      elsif ~IrBuiltin.IsTypeArg(id) then args[k].val := Value(g, a)
      end;
      if IrNode.IsString(g, args[k].ty) then args[k].ty := IrNode.TChar end
    end;
    inc(k); a := IrNode.Next(g, a)
  end;
  result := IrBuiltin.Emit(g, id, n, args, k);
  return result
end Builtin;

(*@ purpose: Добавить к args аргумент n для параметра типа ft (isVar -- var): адрес и
      длины открытых размерностей или значение.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (n >= 1) & (ft >= 1)
    variant: n
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^, args
    example: для s в P(s) с procedure P(var s: array of char) -- адрес s и длина
*)
procedure Pass(g: IrCtx.Gen; n, ft: integer; isVar: boolean; var args: IrCall.Args);
  var d: integer; l: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((n >= 1) & (ft >= 1), 21);
  if isVar or ~IrNode.IsScalar(g, ft) then
    Loc(g, n, l);
    if ~isVar & (IrNode.OpenDims(g, ft) = 0) & IrNode.IsString(g, l.ty) then StrCopy(g, l, ft)
    end;
    IrCall.Add(args, IrCall.KPtr, 0, l.addr);
    for d := 0 to IrNode.OpenDims(g, ft) - 1 do
      IrCall.Add(args, IrCall.KLen, 0, IrLoc.Len(g, l, d))
    end
  elsif IrNode.IsLinear(g, ft) then IrCall.Add(args, IrCall.KValue, ft, Take(g, n))
  else IrCall.Add(args, IrCall.KValue, ft, Scalar(g, n, ft))
  end
end Pass;

(*@ purpose: Вызов процедуры или встроенной (узел n -- NCall или NCallStmt); результат --
      значение функции или 0.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: n >= 1
    variant: n
    post 60: (result >= 0) & (result <= g.temps)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: для Out.Int(x, 0) -- call void @"Out.Int"(i32 %t.k, i32 %t.m)
*)
procedure Call*(g: IrCtx.Gen; n: integer): integer;
  var result, callee, id, sig, fn, a, k: integer; args: IrCall.Args;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(n >= 1, 21);
  callee := IrNode.Child(g, n, 0); id := IrNode.Builtin(g, callee);
  if IrLoc.IsProcAdr(g, n) then result := IrLoc.ProcAdr(g, n)
  elsif id > 0 then result := Builtin(g, n, id)
  else
    sig := IrCtx.TypeOf(g, callee); fn := 0;
    if IrNode.Form(g, callee) # IrNode.FProc then fn := Value(g, callee) end;
    IrCall.Clear(args); k := 0; a := IrNode.Child(g, n, 1);
    (*@ invariant -: в args -- аргументы до a, k -- их число
        variant: n - a
    *)
    while a # 0 do
      Pass(g, a, IrNode.FormalType(g, sig, k), IrNode.FormalIsVar(g, sig, k), args);
      inc(k); a := IrNode.Next(g, a)
    end;
    if fn = 0 then result := IrCall.Emit(g, IrCtx.ObjOf(g, callee), 0, sig, args)
    else result := IrCall.Emit(g, 0, fn, sig, args)
    end
  end;
  assert((result >= 0) & (result <= g.temps), 60);
  return result
end Call;

procedure Value*(g: IrCtx.Gen; n: integer): integer;
  var result, form, t: integer; l: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(n >= 1, 21);
  form := IrNode.Form(g, n); t := IrCtx.TypeOf(g, n);
  if (form = IrNode.FString) & IrCtx.IsConst(g, n) then
    result := IrCtx.Const(g, IrNode.TChar, IrCtx.Value(g, n))
  elsif form = IrNode.FConst then result := IrCtx.Const(g, t, IrCtx.Value(g, n))
  elsif form = IrNode.FNil then result := IrCtx.Const(g, t, 0)
  elsif form = IrNode.FReal then result := IrLit.Real(g, n)
  elsif form = IrNode.FRealConst then result := RealConst(g, n)
  elsif form = IrNode.FProc then result := ProcAddr(g, n)
  elsif form = IrNode.FUnary then
    result := IrOps.Unary(g, IrNode.Op(g, n), Scalar(g, IrNode.Child(g, n, 0), t), t)
  elsif form = IrNode.FBinary then result := Binary(g, n)
  elsif form = IrNode.FSet then result := SetValue(g, n)
  elsif form = IrNode.FCall then result := Call(g, n)
  else Loc(g, n, l); result := IrLoc.Load(g, l)
  end;
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end Value;

end IrExpr.
