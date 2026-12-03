(*@ module: IrLoc
    kind: lib
    purpose: Места в памяти для IR: переменные, поля, элементы массивов, разыменование;
      загрузка, запись и копирование значений; адрес входа обработчика прерывания
      (Machine.ProcAdr, Y-5; сам вход выводит IrSystem).
    note: Место (Loc) -- временное значение с адресом, тип и длины открытых размерностей
      (временные i64, сверху вниз). Локальная переменная или параметр с объектом o имеет адрес
      %v.o (alloca или сам аргумент-адрес), длины открытого параметра -- аргументы %v.o.lK.
      Глобальная переменная -- @"M.x". Указатель на открытый массив указывает на заголовок из
      i64-длин размерностей, за которым идут элементы (docs/IR.md, раздел 3). Проверки
      индекса и nil вызывают ловушки IrCtx. Загруженный указатель для сборщика сразу
      сохраняется в ячейку кадра теневого стека (IrGc.Keep): объект жив, пока значение
      используется, даже если место, откуда оно взято, изменит вызванная процедура.
*)
module IrLoc;

import Ast, IrCtx, IrGc, IrType, Names, Symbols, Types;

const
  MaxDims* = 8;    (* наибольшее число открытых размерностей *)

type
  Loc* = record
    addr*: integer;                  (* временное значение-адрес; 0 -- нет *)
    ty*: integer;                    (* тип значения по адресу *)
    dims*: integer;                  (* число открытых размерностей в начале ty *)
    lens*: array MaxDims of integer; (* их длины: временные i64 *)
    val*: integer                    (* для аргументов-значений: временное значение, иначе 0 *)
  end;

(*@ purpose: Пустое место.
    modifies: l
    example: после Clear(l) l.addr = 0
*)
procedure Clear*(var l: Loc);
  var k: integer;
begin
  l.addr := 0; l.ty := Types.NoType; l.dims := 0; l.val := 0;
  for k := 0 to MaxDims - 1 do l.lens[k] := 0 end
end Clear;

(*@ purpose: Номер модуля (в g.modScopes), которому принадлежит область scope, или -1.
    pre 20: g # nil
    post 60: (result >= -1) & (result < g.nmods)
    modifies: -
    example: для области модуля Out -- его номер
*)
procedure ModOf(g: IrCtx.Gen; scope: longint): integer;
  var result, k: integer;
begin
  assert(g # nil, 20);
  result := -1; k := 0;
  (*@ invariant -: области модулей 0..k-1 не равны scope или result # -1
      variant: g.nmods - k
  *)
  while (result < 0) & (k < g.nmods) do
    if g.modScopes[k] = scope then result := k end;
    inc(k)
  end;
  assert((result >= -1) & (result < g.nmods), 60);
  return result
end ModOf;

(*@ purpose: Объект o описан на уровне модуля (глобальная переменная, процедура, константа).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (o < Symbols.ObjCount(g.c.syms))
    modifies: -
    example: IsGlobal(g, объект процедуры) = true
*)
procedure IsGlobal*(g: IrCtx.Gen; o: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (o < Symbols.ObjCount(g.c.syms)), 21);
  result := ModOf(g, Symbols.Get(g.c.syms, o, Symbols.FScope)) >= 0;
  return result
end IsGlobal;

(*@ purpose: Дописать имя глобального объекта o: @"M.имя".
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (o < Symbols.ObjCount(g.c.syms)) & IsGlobal(g, o)
    modifies: g.out^
    example: для процедуры Ln модуля Out дописывает @"Out.Ln"
*)
procedure Global*(g: IrCtx.Gen; o: integer);
  var name: array IrCtx.NameLen of char; id: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (o < Symbols.ObjCount(g.c.syms)) & IsGlobal(g, o), 21);
  id := short(Symbols.Get(g.c.syms, o, Symbols.FName));
  name[0] := 0X;
  if (id >= 0) & (Names.Length(g.c.names, id) < len(name)) then Names.Get(g.c.names, id, name) end;
  IrCtx.S(g, "@");
  IrCtx.S(g, 22X); IrCtx.S(g, g.modNames[ModOf(g, Symbols.Get(g.c.syms, o, Symbols.FScope))]);
  IrCtx.S(g, "."); IrCtx.S(g, name); IrCtx.S(g, 22X)
end Global;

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

(*@ purpose: Значение вызова n Machine.ProcAdr(P): адрес входа обработчика P этого модуля.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & IsProcAdr(g, n)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: %t.5 = ptrtoint ptr @"KTimer.Tick.%intr" to i64
*)
procedure ProcAdr*(g: IrCtx.Gen; n: integer): integer;
  var result, a: integer; name: array IrCtx.NameLen of char;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & IsProcAdr(g, n), 21);
  a := Ast.Child(g.c.tree, n, 1); name[0] := 0X;
  if (a # Ast.NoNode) & (Ast.StringLength(g.c.tree, Ast.Str(g.c.tree, a)) < len(name)) then
    Ast.GetString(g.c.tree, Ast.Str(g.c.tree, a), name)
  end;
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "ptrtoint ptr @"); IrCtx.S(g, 22X); IrCtx.S(g, g.modName);
  IrCtx.S(g, "."); IrCtx.S(g, name); IrCtx.S(g, ".%intr"); IrCtx.S(g, 22X); IrCtx.S(g, " to i64");
  IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end ProcAdr;

(*@ purpose: Дописать ссылку на адрес объекта o: глобальное имя или %v.o.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (o < Symbols.ObjCount(g.c.syms))
    modifies: g.out^
    example: для локальной переменной с объектом 12 дописывает %v.12
*)
procedure Ref*(g: IrCtx.Gen; o: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (o < Symbols.ObjCount(g.c.syms)), 21);
  if IsGlobal(g, o) then Global(g, o) else IrCtx.S(g, "%v."); IrCtx.I(g, o) end
end Ref;

(*@ purpose: Место переменной или параметра o.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (o < Symbols.ObjCount(g.c.syms))
    pre 22: IrType.OpenDims(g.c.types, short(Symbols.Get(g.c.syms, o, Symbols.FType))) <= MaxDims
    post 60: l.addr >= 1
    modifies: g^, g.out^, l
    example: для x: integer -- адрес x и тип integer
*)
procedure Var*(g: IrCtx.Gen; o: integer; var l: Loc);
  var k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (o < Symbols.ObjCount(g.c.syms)), 21);
  assert(IrType.OpenDims(g.c.types, short(Symbols.Get(g.c.syms, o, Symbols.FType))) <= MaxDims,
    22);
  Clear(l);
  l.ty := short(Symbols.Get(g.c.syms, o, Symbols.FType));
  l.addr := IrCtx.Temp(g);
  IrCtx.Def(g, l.addr); IrCtx.S(g, "getelementptr i8, ptr "); Ref(g, o); IrCtx.S(g, ", i64 0");
  IrCtx.Ln(g);
  l.dims := IrType.OpenDims(g.c.types, l.ty);
  for k := 0 to l.dims - 1 do
    l.lens[k] := IrCtx.Temp(g);
    IrCtx.Def(g, l.lens[k]); IrCtx.S(g, "add i64 %v."); IrCtx.I(g, o); IrCtx.S(g, ".l");
    IrCtx.I(g, k); IrCtx.S(g, ", 0"); IrCtx.Ln(g)
  end;
  assert(l.addr >= 1, 60)
end Var;

(*@ purpose: Временное i64 -- размер в байтах значения типа t (не открытого массива).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & ~IrType.IsOpen(g.c.types, t)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: для integer -- 4 (через getelementptr от null)
*)
procedure Size*(g: IrCtx.Gen; t: integer): integer;
  var result, p: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & ~IrType.IsOpen(g.c.types, t), 21);
  p := IrCtx.Temp(g);
  IrCtx.Def(g, p); IrCtx.S(g, "getelementptr "); IrCtx.M(g, t); IrCtx.S(g, ", ptr null, i64 1");
  IrCtx.Ln(g);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "ptrtoint ptr "); IrCtx.T(g, p); IrCtx.S(g, " to i64");
  IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Size;

(*@ purpose: Тип элементов массива t после снятия k размерностей.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & (k >= 0)
    modifies: -
    example: Elem(g, array of array 3 of char, 2) -- char
*)
procedure Elem(g: IrCtx.Gen; t, k: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & (k >= 0), 21);
  result := t;
  (*@ invariant -: снято несколько размерностей, осталось k
      variant: k
  *)
  while (k > 0) & (Types.Kind(g.c.types, result) = Types.KArray) do
    result := Types.Base(g.c.types, result); dec(k)
  end;
  return result
end Elem;

(*@ purpose: Временное i64 -- длина размерности dim места l (открытой -- из l.lens).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: dim >= 0
    post 60: result >= 1
    modifies: g^, g.out^
    example: для array 8 of char и dim = 0 -- 8; для строки "abc" -- 4
*)
procedure Len*(g: IrCtx.Gen; var l: Loc; dim: integer): integer;
  var result, t: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(dim >= 0, 21);
  if dim < l.dims then
    result := l.lens[dim]
  else
    t := Elem(g, l.ty, dim);
    result := IrCtx.Temp(g);
    IrCtx.Def(g, result); IrCtx.S(g, "add i64 0, ");
    if Types.Kind(g.c.types, t) = Types.TString then IrCtx.I(g, Types.Len(g.c.types, t) + 1)
    elsif Types.Kind(g.c.types, t) = Types.KArray then IrCtx.I(g, Types.Len(g.c.types, t))
    else IrCtx.I(g, 1)
    end;
    IrCtx.Ln(g)
  end;
  assert(result >= 1, 60);
  return result
end Len;

(*@ purpose: Временное i64 -- размер в байтах всего значения места l (с открытыми
      размерностями).
    pre 20: (g # nil) & (g.c # nil)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: для параметра a: array of integer длины n -- 4 * n
*)
procedure Bytes*(g: IrCtx.Gen; var l: Loc): integer;
  var result, k, prev: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := Size(g, Elem(g, l.ty, l.dims));
  for k := 0 to l.dims - 1 do
    prev := result; result := IrCtx.Temp(g);
    IrCtx.Def(g, result); IrCtx.S(g, "mul i64 "); IrCtx.T(g, prev); IrCtx.S(g, ", ");
    IrCtx.T(g, l.lens[k]); IrCtx.Ln(g)
  end;
  assert(result = g.temps, 60);
  return result
end Bytes;

(*@ purpose: Загрузить скалярное значение места l (boolean -- i8 в i1).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (l.addr >= 1) & (l.ty >= 1) & IrType.IsScalar(g.c.types, l.ty)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: для x: integer дописывает load i32
*)
procedure Load*(g: IrCtx.Gen; var l: Loc): integer;
  var result, raw: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((l.addr >= 1) & (l.ty >= 1) & IrType.IsScalar(g.c.types, l.ty), 21);
  raw := IrCtx.Temp(g);
  IrCtx.Def(g, raw); IrCtx.S(g, "load "); IrCtx.M(g, l.ty); IrCtx.S(g, ", ptr ");
  IrCtx.T(g, l.addr); IrCtx.Ln(g);
  result := raw; IrGc.Keep(g, raw, l.ty);
  if Types.Kind(g.c.types, l.ty) = Types.TBool then
    result := IrCtx.Temp(g);
    IrCtx.Def(g, result); IrCtx.S(g, "trunc i8 "); IrCtx.T(g, raw); IrCtx.S(g, " to i1");
    IrCtx.Ln(g)
  end;
  assert(result = g.temps, 60);
  return result
end Load;

(*@ purpose: Записать скалярное значение v (тип значения -- l.ty) в место l.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (l.addr >= 1) & (l.ty >= 1) & IrType.IsScalar(g.c.types, l.ty)
    pre 22: (v >= 1) & (v <= g.temps)
    modifies: g^, g.out^
    example: для x: boolean дописывает zext i1 и store i8
*)
procedure Store*(g: IrCtx.Gen; var l: Loc; v: integer);
  var w: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((l.addr >= 1) & (l.ty >= 1) & IrType.IsScalar(g.c.types, l.ty), 21);
  assert((v >= 1) & (v <= g.temps), 22);
  w := v;
  if Types.Kind(g.c.types, l.ty) = Types.TBool then
    w := IrCtx.Temp(g);
    IrCtx.Def(g, w); IrCtx.S(g, "zext i1 "); IrCtx.T(g, v); IrCtx.S(g, " to i8"); IrCtx.Ln(g)
  end;
  IrCtx.Ins(g, "store "); IrCtx.M(g, l.ty); IrCtx.S(g, " "); IrCtx.T(g, w);
  IrCtx.S(g, ", ptr "); IrCtx.T(g, l.addr); IrCtx.Ln(g)
end Store;

(*@ purpose: Скопировать n байт (временное i64) с адреса src по адресу dst.
    pre 20: g # nil
    pre 21: (dst >= 1) & (src >= 1) & (n >= 1)
    modifies: g.out^
    example: присваивание записей
*)
procedure Copy*(g: IrCtx.Gen; dst, src, n: integer);
begin
  assert(g # nil, 20);
  assert((dst >= 1) & (src >= 1) & (n >= 1), 21);
  IrCtx.Ins(g, "call void @llvm.memmove.p0.p0.i64(ptr "); IrCtx.T(g, dst); IrCtx.S(g, ", ptr ");
  IrCtx.T(g, src); IrCtx.S(g, ", i64 "); IrCtx.T(g, n); IrCtx.S(g, ", i1 false)"); IrCtx.Ln(g)
end Copy;

(*@ purpose: Перейти от записи (места l) к её полю номер k.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (l.addr >= 1) & (l.ty >= 1) & (Types.Kind(g.c.types, l.ty) = Types.KRecord)
    pre 22: (k >= 0) & (k < Types.MemberCount(g.c.types, l.ty))
    modifies: g^, g.out^, l
    example: r.x -- поле 0 записи r
*)
procedure Field*(g: IrCtx.Gen; var l: Loc; k: integer);
  var a: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((l.addr >= 1) & (l.ty >= 1) & (Types.Kind(g.c.types, l.ty) = Types.KRecord), 21);
  assert((k >= 0) & (k < Types.MemberCount(g.c.types, l.ty)), 22);
  a := IrCtx.Temp(g);
  IrCtx.Def(g, a); IrCtx.S(g, "getelementptr "); IrCtx.M(g, l.ty); IrCtx.S(g, ", ptr ");
  IrCtx.T(g, l.addr); IrCtx.S(g, ", i32 0, i32 "); IrCtx.I(g, k); IrCtx.Ln(g);
  l.addr := a; l.ty := Types.MemberType(g.c.types, l.ty, k); l.dims := 0
end Field;

(*@ purpose: Разыменовать указатель из места l (с проверкой nil в строке line): место
      становится значением, на которое он указывает.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (l.addr >= 1) & (l.ty >= 1) & (Types.Kind(g.c.types, l.ty) = Types.KPointer)
    pre 22: IrType.OpenDims(g.c.types, Types.Base(g.c.types, l.ty)) <= MaxDims
    modifies: g^, g.out^, l
    example: p^ для p: pointer to array of char -- длина из заголовка, элементы за ним
*)
procedure Deref*(g: IrCtx.Gen; var l: Loc; line: integer);
  var p, ok, k, q: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((l.addr >= 1) & (l.ty >= 1) & (Types.Kind(g.c.types, l.ty) = Types.KPointer), 21);
  assert(IrType.OpenDims(g.c.types, Types.Base(g.c.types, l.ty)) <= MaxDims, 22);
  p := Load(g, l);
  ok := IrCtx.Temp(g);
  IrCtx.Def(g, ok); IrCtx.S(g, "icmp ne ptr "); IrCtx.T(g, p); IrCtx.S(g, ", null"); IrCtx.Ln(g);
  IrCtx.Check(g, ok, IrCtx.TrapNil, line);
  l.ty := Types.Base(g.c.types, l.ty); l.dims := IrType.OpenDims(g.c.types, l.ty);
  for k := 0 to l.dims - 1 do
    q := IrCtx.Temp(g);
    IrCtx.Def(g, q); IrCtx.S(g, "getelementptr i64, ptr "); IrCtx.T(g, p); IrCtx.S(g, ", i64 ");
    IrCtx.I(g, k); IrCtx.Ln(g);
    l.lens[k] := IrCtx.Temp(g);
    IrCtx.Def(g, l.lens[k]); IrCtx.S(g, "load i64, ptr "); IrCtx.T(g, q); IrCtx.Ln(g)
  end;
  l.addr := IrCtx.Temp(g);
  IrCtx.Def(g, l.addr); IrCtx.S(g, "getelementptr i8, ptr "); IrCtx.T(g, p); IrCtx.S(g, ", i64 ");
  IrCtx.I(g, 8 * l.dims); IrCtx.Ln(g)
end Deref;

(*@ purpose: Перейти от массива (места l) к его элементу с индексом idx (временное i64), с
      проверкой границы в строке line.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (l.addr >= 1) & (l.ty >= 1) & (Types.Kind(g.c.types, l.ty) = Types.KArray)
    pre 22: (idx >= 1) & (idx <= g.temps)
    modifies: g^, g.out^, l
    example: a[i] для a: array 10 of integer -- проверка i < 10 без знака
*)
procedure Index*(g: IrCtx.Gen; var l: Loc; idx, line: integer);
  var n, ok, stride, off, a, k, prev: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((l.addr >= 1) & (l.ty >= 1) & (Types.Kind(g.c.types, l.ty) = Types.KArray), 21);
  assert((idx >= 1) & (idx <= g.temps), 22);
  n := Len(g, l, 0);
  ok := IrCtx.Temp(g);
  IrCtx.Def(g, ok); IrCtx.S(g, "icmp ult i64 "); IrCtx.T(g, idx); IrCtx.S(g, ", "); IrCtx.T(g, n);
  IrCtx.Ln(g);
  IrCtx.Check(g, ok, IrCtx.TrapIndex, line);
  a := IrCtx.Temp(g);
  if l.dims = 0 then
    IrCtx.Def(g, a); IrCtx.S(g, "getelementptr "); IrCtx.M(g, l.ty); IrCtx.S(g, ", ptr ");
    IrCtx.T(g, l.addr); IrCtx.S(g, ", i64 0, i64 "); IrCtx.T(g, idx); IrCtx.Ln(g)
  else
    off := idx;
    for k := 1 to l.dims - 1 do
      prev := off; off := IrCtx.Temp(g);
      IrCtx.Def(g, off); IrCtx.S(g, "mul i64 "); IrCtx.T(g, prev); IrCtx.S(g, ", ");
      IrCtx.T(g, l.lens[k]); IrCtx.Ln(g)
    end;
    stride := Elem(g, l.ty, l.dims);
    IrCtx.Def(g, a); IrCtx.S(g, "getelementptr "); IrCtx.M(g, stride); IrCtx.S(g, ", ptr ");
    IrCtx.T(g, l.addr); IrCtx.S(g, ", i64 "); IrCtx.T(g, off); IrCtx.Ln(g);
    for k := 1 to l.dims - 1 do l.lens[k - 1] := l.lens[k] end;
    dec(l.dims)
  end;
  l.addr := a; l.ty := Types.Base(g.c.types, l.ty)
end Index;

(*@ purpose: Сохранить значение v типа t в ячейку кадра, если это указатель для сборщика.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (v >= 1) & (v <= g.temps)
    modifies: g^, g.out^
    example: Keep(g, результат вызова, P)
*)
procedure Keep*(g: IrCtx.Gen; v, t: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((v >= 1) & (v <= g.temps), 21);
  IrGc.Keep(g, v, t)
end Keep;

(*@ purpose: Внести переменную %v.o типа t (count элементов: временное i64; 0 -- один) в кадр
      теневого стека, если в ней есть указатели (IrGc.Var).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (t >= 1) & (count >= 0)
    modifies: g^, g.out^, g.glob^
    example: Root(g, 7, P, 0) для var q: P
*)
procedure Root*(g: IrCtx.Gen; o, t, count: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (t >= 1) & (count >= 0), 21);
  IrGc.Var(g, o, t, count)
end Root;

(*@ purpose: Дописать в вывод описатель типа t для сборщика (ptr @okc.gc.t или null).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: g^, g.out^, g.glob^
    example: new(p) -- call ptr @okc_gcnew(i64 16, ptr @okc.gc.9, ptr @okc.gc)
*)
procedure Desc*(g: IrCtx.Gen; t: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  IrGc.Desc(g, g.out, t)
end Desc;

(*@ purpose: Есть ли в значениях типа t указатели, которые видит сборщик (IrGc.HasPtr).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: HasPtr(g, P) -- истина, HasPtr(g, integer) -- ложь
*)
procedure HasPtr*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := IrGc.HasPtr(g, t);
  return result
end HasPtr;

end IrLoc.
