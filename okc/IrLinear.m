(*@ module: IrLinear
    kind: lib
    purpose: Обменная куча в IR (PROCESSES.md, раздел 3): запись в проверяемое место,
      освобождение (dispose) и проверка потерянных объектов при выходе из процедуры.
    note: Объект обменной кучи создаёт @okc_xnew по раскладке ссылок (IrLayout); освобождает
      его со всем, чем он владеет, @okc_dispose, конец канала закрывает @okc_close: рантайм
      обходит объект по раскладке из его заголовка (docs/IR.md, раздел 3).
*)
module IrLinear;

import IrCtx, IrLoc, IrNode, Symbols, TypeRel, Types;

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

(*@ purpose: Освободить объект v (значение линейного указателя типа t, может быть nil) со
      всем, чем он владеет (okc_dispose), или закрыть конец канала (okc_close).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: IsPtr(g, t) & (v >= 1) & (v <= g.temps)
    modifies: g.out^
    example: dispose(l) -- call void @okc_dispose(ptr %t.k)
*)
procedure Free*(g: IrCtx.Gen; v, t: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(IsPtr(g, t) & (v >= 1) & (v <= g.temps), 21);
  if Types.Kind(g.c.types, t) = Types.KEndpoint then IrCtx.Ins(g, "call void @okc_close(ptr ")
  else IrCtx.Ins(g, "call void @okc_dispose(ptr ")
  end;
  IrCtx.T(g, v); IrCtx.S(g, ")"); IrCtx.Ln(g)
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
    else Free(g, v, l.ty)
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

end IrLinear.
