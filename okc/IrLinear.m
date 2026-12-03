(*@ module: IrLinear
    kind: lib
    purpose: Обменная куча в IR (PROCESSES.md, раздел 3): запись в проверяемое место,
      освобождение (dispose) и проверка потерянных объектов при выходе из процедуры.
    note: Объект обменной кучи создаёт @okc_xnew и освобождает @okc_xfree. Для каждого
      линейного указателя или конца канала T, который освобождается, строится функция
      @okc.free.T(ptr) (конец канала она закрывает: @okc_close):
      она освобождает всё, чем объект владеет через линейные поля и элементы, затем сам
      объект. Функции регистрируются в g.frees при первом обращении и выводятся Pending
      после модуля (по одной на тип на всю программу). Последнее линейное поле записи
      освобождается после самого объекта хвостовым вызовом, поэтому освобождение списка --
      цикл, а не рекурсия.
*)
module IrLinear;

import IrBuf, IrCtx, IrLoc, IrNode, Symbols, TypeRel, Types;

const
  MaxDepth = 16;    (* глубина вложенности записей и массивов при обходе *)

(*@ purpose: Тип t -- линейный указатель.
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для linear pointer to R -- истина
*)
procedure IsPtr*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := (t > Types.NoType) & (t < Types.Count(g.c.types))
    & TypeRel.IsLinearPtr(g.c.types, t);
  return result
end IsPtr;

(*@ purpose: Тип t содержит линейный указатель (или сам им является).
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для array 4 of Line -- истина
*)
procedure Holds(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := (t > Types.NoType) & (t < Types.Count(g.c.types)) & TypeRel.IsLinear(g.c.types, t);
  return result
end Holds;

(*@ purpose: Обозначение n -- отслеживаемое место (локальная переменная или параметр-значение
      процедуры): его пустоту проверил компилятор (X-7), проверка при выполнении не нужна.
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для локальной l: Line -- истина, для p.next -- ложь
*)
procedure Tracked*(g: IrCtx.Gen; n: integer): boolean;
  var result: boolean; o, k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := false;
  if IrNode.Form(g, n) = IrNode.FVar then
    o := IrCtx.ObjOf(g, n);
    if (o >= 1) & ~IrLoc.IsGlobal(g, o) then
      k := short(Symbols.Get(g.c.syms, o, Symbols.FKind));
      result := (k = Symbols.OVar) or (k = Symbols.OParam)
    end
  end;
  return result
end Tracked;

(*@ purpose: Записать значение линейного указателя v в место l; если check -- сначала
      проверить, что место пусто (X-9, ловушка TrapSlot в строке line).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (l.addr >= 1) & IsPtr(g, l.ty)
    pre 22: (v >= 1) & (v <= g.temps)
    modifies: g^, g.out^
    example: p.next := q -- проверка p.next = nil, затем запись
*)
procedure Put*(g: IrCtx.Gen; var l: IrLoc.Loc; v: integer; check: boolean; line: integer);
  var old, ok: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((l.addr >= 1) & IsPtr(g, l.ty), 21);
  assert((v >= 1) & (v <= g.temps), 22);
  if check then
    old := IrLoc.Load(g, l); ok := IrCtx.Temp(g);
    IrCtx.Def(g, ok); IrCtx.S(g, "icmp eq ptr "); IrCtx.T(g, old); IrCtx.S(g, ", null");
    IrCtx.Ln(g);
    IrCtx.Check(g, ok, IrCtx.TrapSlot, line)
  end;
  IrLoc.Store(g, l, v)
end Put;

(*@ purpose: Зарегистрировать функцию освобождения @okc.free.t для линейного указателя или
      конца канала t, если её ещё нет (выводит Pending).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: IsPtr(g, t)
    pre 22: g.nfrees < IrCtx.MaxFrees
    modifies: g^
*)
procedure Register*(g: IrCtx.Gen; t: integer);
  var k: integer; found: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(IsPtr(g, t), 21);
  assert(g.nfrees < IrCtx.MaxFrees, 22);
  found := false;
  (*@ invariant -: типы 0 .. k - 1 не равны t или found
      variant: g.nfrees - k
  *)
  for k := 0 to g.nfrees - 1 do found := found or (g.frees[k] = t) end;
  if ~found then g.frees[g.nfrees] := t; inc(g.nfrees) end
end Register;

(*@ purpose: Освободить объект v (значение линейного указателя типа t, может быть nil) и всё,
      чем он владеет; tail -- хвостовой вызов.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: IsPtr(g, t) & (v >= 1) & (v <= g.temps)
    modifies: g^, g.out^
    example: dispose(l) -- call void @okc.free.T(ptr %t.k)
*)
procedure Free*(g: IrCtx.Gen; v, t: integer; tail: boolean);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(IsPtr(g, t) & (v >= 1) & (v <= g.temps), 21);
  Register(g, t);
  if tail then IrCtx.Ins(g, "tail call void @okc.free.") else IrCtx.Ins(g, "call void @okc.free.")
  end;
  IrCtx.I(g, t); IrCtx.S(g, "(ptr "); IrCtx.T(g, v); IrCtx.S(g, ")"); IrCtx.Ln(g)
end Free;

(*@ purpose: Обойти значение места l: каждый линейный указатель в нём освободить (lost
      ложно) или проверить на nil (lost истинно, ловушка TrapLost в строке line).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: l.addr >= 1
    variant: depth
    modifies: g^, g.out^, g.entry^
    example: для record a: array 2 of Line end -- обход двух элементов
*)
procedure ^ Walk(g: IrCtx.Gen; var l: IrLoc.Loc; lost: boolean; line, depth: integer);

(*@ purpose: Обойти элементы массива l (Walk для каждого).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (l.addr >= 1) & (Types.Kind(g.c.types, l.ty) = Types.KArray)
    pre 22: depth >= 1
    variant: depth
    modifies: g^, g.out^, g.entry^
*)
procedure Elements(g: IrCtx.Gen; var l: IrLoc.Loc; lost: boolean; line, depth: integer);
  var n, i, slot, more, next, head, body, done: integer; e: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((l.addr >= 1) & (Types.Kind(g.c.types, l.ty) = Types.KArray), 21);
  assert(depth >= 1, 22);
  n := IrLoc.Len(g, l, 0); slot := IrCtx.Slot(g, Types.TLong);
  head := IrCtx.Label(g); body := IrCtx.Label(g); done := IrCtx.Label(g);
  IrCtx.Ins(g, "store i64 0, ptr "); IrCtx.T(g, slot); IrCtx.Ln(g);
  IrCtx.Place(g, head);
  i := IrCtx.Temp(g);
  IrCtx.Def(g, i); IrCtx.S(g, "load i64, ptr "); IrCtx.T(g, slot); IrCtx.Ln(g);
  more := IrCtx.Temp(g);
  IrCtx.Def(g, more); IrCtx.S(g, "icmp slt i64 "); IrCtx.T(g, i); IrCtx.S(g, ", ");
  IrCtx.T(g, n); IrCtx.Ln(g);
  IrCtx.CondBr(g, more, body, done);
  IrCtx.Place(g, body);
  e := l; IrLoc.Index(g, e, i, line); Walk(g, e, lost, line, depth - 1);
  next := IrCtx.Temp(g);
  IrCtx.Def(g, next); IrCtx.S(g, "add i64 "); IrCtx.T(g, i); IrCtx.S(g, ", 1"); IrCtx.Ln(g);
  IrCtx.Ins(g, "store i64 "); IrCtx.T(g, next); IrCtx.S(g, ", ptr "); IrCtx.T(g, slot);
  IrCtx.Ln(g);
  IrCtx.Br(g, head);
  IrCtx.Place(g, done)
end Elements;

procedure Walk(g: IrCtx.Gen; var l: IrLoc.Loc; lost: boolean; line, depth: integer);
  var v, ok, k: integer; f: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(l.addr >= 1, 21);
  if (depth <= 0) or ~Holds(g, l.ty) then (* нечего обходить *)
  elsif IsPtr(g, l.ty) then
    v := IrLoc.Load(g, l);
    if lost then
      ok := IrCtx.Temp(g);
      IrCtx.Def(g, ok); IrCtx.S(g, "icmp eq ptr "); IrCtx.T(g, v); IrCtx.S(g, ", null");
      IrCtx.Ln(g);
      IrCtx.Check(g, ok, IrCtx.TrapLost, line)
    else Free(g, v, l.ty, false)
    end
  elsif Types.Kind(g.c.types, l.ty) = Types.KArray then Elements(g, l, lost, line, depth)
  elsif Types.Kind(g.c.types, l.ty) = Types.KRecord then
    (*@ invariant -: поля 0 .. k - 1 обойдены
        variant: Types.MemberCount(g.c.types, l.ty) - k
    *)
    for k := 0 to Types.MemberCount(g.c.types, l.ty) - 1 do
      f := l; IrLoc.Field(g, f, k); Walk(g, f, lost, line, depth - 1)
    end
  end
end Walk;

(*@ purpose: Если описание d -- локальная запись или массив с линейными указателями,
      проверить, что они пусты (ловушка TrapLost в строке описания).
    pre 20: (g # nil) & (g.c # nil)
    modifies: g^, g.out^, g.entry^
*)
procedure LeaveVar(g: IrCtx.Gen; d: integer);
  var o, t: integer; l: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  o := IrCtx.ObjOf(g, d); t := Types.NoType;
  if (o >= 1) & (Symbols.Get(g.c.syms, o, Symbols.FKind) = Symbols.OVar) then
    t := short(Symbols.Get(g.c.syms, o, Symbols.FType))
  end;
  if Holds(g, t) & ~IsPtr(g, t) then
    IrLoc.Var(g, o, l); Walk(g, l, true, IrCtx.Line(g, d), MaxDepth)
  end
end LeaveVar;

(*@ purpose: Перед выходом из процедуры g.proc: локальные записи и массивы с линейными
      указателями должны быть пусты (иначе ловушка TrapLost).
    pre 20: (g # nil) & (g.c # nil)
    modifies: g^, g.out^, g.entry^
    example: procedure P; var a: array 2 of Line; begin new(a[0]) end P -- ловушка при выходе
*)
procedure Leave*(g: IrCtx.Gen);
  var d: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  if g.proc # 0 then
    d := IrNode.Child(g, g.proc, 2);
    (*@ invariant -: локальные описания до d проверены
        variant: g.proc - d
    *)
    while (d # 0) & (d < g.proc) do LeaveVar(g, d); d := IrNode.Next(g, d) end
  end
end Leave;

(*@ purpose: Тело функции освобождения объекта p (не nil) линейного указателя t: всё, чем он
      владеет, затем сам объект; последнее линейное поле записи -- хвостовым вызовом после.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: IsPtr(g, t) & (Types.Kind(g.c.types, t) = Types.KPointer) & (p >= 1)
    modifies: g^, g.out^, g.entry^
*)
procedure FreeObject(g: IrCtx.Gen; t, p: integer);
  var slot, k, last, v: integer; l, f: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(IsPtr(g, t) & (Types.Kind(g.c.types, t) = Types.KPointer) & (p >= 1), 21);
  slot := IrCtx.Slot(g, t);
  IrCtx.Ins(g, "store ptr "); IrCtx.T(g, p); IrCtx.S(g, ", ptr "); IrCtx.T(g, slot); IrCtx.Ln(g);
  IrLoc.Clear(l); l.addr := slot; l.ty := t; IrLoc.Deref(g, l, 0);
  last := -1; v := 0;
  if Types.Kind(g.c.types, l.ty) = Types.KRecord then
    (*@ invariant -: last -- последнее линейное поле-указатель среди 0 .. k - 1
        variant: Types.MemberCount(g.c.types, l.ty) - k
    *)
    for k := 0 to Types.MemberCount(g.c.types, l.ty) - 1 do
      if IsPtr(g, Types.MemberType(g.c.types, l.ty, k)) then last := k end
    end;
    (*@ invariant -: поля 0 .. k - 1 обойдены; значение поля last -- в v
        variant: Types.MemberCount(g.c.types, l.ty) - k
    *)
    for k := 0 to Types.MemberCount(g.c.types, l.ty) - 1 do
      f := l; IrLoc.Field(g, f, k);
      if k = last then v := IrLoc.Load(g, f) else Walk(g, f, false, 0, MaxDepth) end
    end
  else Walk(g, l, false, 0, MaxDepth)
  end;
  IrCtx.Ins(g, "call void @okc_xfree(ptr "); IrCtx.T(g, p); IrCtx.S(g, ")"); IrCtx.Ln(g);
  if last >= 0 then
    f := l; IrLoc.Field(g, f, last); Free(g, v, f.ty, true)
  end
end FreeObject;

(*@ purpose: Тело функции освобождения значения p (не nil) типа t: конец канала закрывается
      (@okc_close), объект линейного указателя освобождается FreeObject.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: IsPtr(g, t) & (p >= 1)
    modifies: g^, g.out^, g.entry^
*)
procedure FreeBody(g: IrCtx.Gen; t, p: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(IsPtr(g, t) & (p >= 1), 21);
  if Types.Kind(g.c.types, t) = Types.KEndpoint then
    IrCtx.Ins(g, "call void @okc_close(ptr "); IrCtx.T(g, p); IrCtx.S(g, ")"); IrCtx.Ln(g)
  else FreeObject(g, t, p)
  end
end FreeBody;

(*@ purpose: Дописать в prog функцию @okc.free.t.
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: IsPtr(g, t)
    modifies: g^, g.out^, g.entry^, prog^
*)
procedure Define(g: IrCtx.Gen; t: integer; prog: IrBuf.Buf);
  var p, c, body, done: integer;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(IsPtr(g, t), 21);
  IrBuf.Clear(g.out); IrBuf.Clear(g.entry);
  p := IrCtx.Temp(g);
  IrBuf.Str(prog, "define internal void @okc.free."); IrBuf.Int(prog, t);
  IrBuf.Str(prog, "(ptr %t."); IrBuf.Int(prog, p); IrBuf.Str(prog, ") {"); IrBuf.Ln(prog);
  body := IrCtx.Label(g); done := IrCtx.Label(g);
  c := IrCtx.Temp(g);
  IrCtx.Def(g, c); IrCtx.S(g, "icmp eq ptr "); IrCtx.T(g, p); IrCtx.S(g, ", null"); IrCtx.Ln(g);
  IrCtx.CondBr(g, c, done, body);
  IrCtx.Place(g, body);
  FreeBody(g, t, p);
  IrCtx.Ins(g, "ret void"); IrCtx.Ln(g); IrCtx.Term(g);
  IrCtx.Place(g, done);
  IrCtx.Ins(g, "ret void"); IrCtx.Ln(g);
  IrBuf.Str(prog, "entry:"); IrBuf.Ln(prog);
  IrBuf.Move(prog, g.entry); IrBuf.Move(prog, g.out);
  IrBuf.Str(prog, "}"); IrBuf.Ln(prog)
end Define;

(*@ purpose: Дописать в prog ещё не выведенные функции освобождения (и те, что понадобятся
      им самим).
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    modifies: g^, g.out^, g.entry^, prog^
    example: после модуля с dispose(l) -- функция @okc.free для типа l
*)
procedure Pending*(g: IrCtx.Gen; prog: IrBuf.Buf);
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  (*@ invariant -: функции g.frees[0 .. g.defined - 1] выведены
      variant: IrCtx.MaxFrees - g.defined
  *)
  while g.defined < g.nfrees do Define(g, g.frees[g.defined], prog); inc(g.defined) end
end Pending;

end IrLinear.
