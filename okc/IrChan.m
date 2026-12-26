(*@ module: IrChan
    kind: lib
    purpose: Обменная куча и каналы в IR: заполнение места после new, dispose, операции
      channel, send, receive, closed, connect, accept и описатели контрактов (PROCESSES.md,
      разделы 3, 4.1 -- 4.3).
    note: Описатель контракта P (тип номер c) -- константа @okc.contract.c = { число состояний,
      число сообщений, @okc.cfree.c, @okc.cnext.c }: функции освобождения сообщений (по номеру
      сообщения) и таблица переходов next[s * число сообщений + m] (целевое состояние + 1 или
      0). Он выводится в g.glob при первом использовании контракта в программе (g.contracts).
      Номер сообщения -- его порядок среди сообщений контракта (Types), номер состояния --
      порядок среди состояний; состояние 0 -- начальное. Конец канала -- ptr рантайма;
      приёмные места заполняются IrLinear.Put (проверяемое место должно быть пусто, X-9).
*)
module IrChan;

import Ast, IrCtx, IrLayout, IrLinear, IrLoc, Predef, Types;

(*@ purpose: Тип t -- линейный указатель или конец канала.
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для linear pointer to R -- истина
*)
procedure IsLinear*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := IrLinear.IsPtr(g, t);
  return result
end IsLinear;

(*@ purpose: Новый объект обменной кучи из bytes байт (временное i64) по раскладке своего
      типа -- в место l первого аргумента вызова n (new): место, которое не отслеживает
      компилятор, должно быть пусто (X-9); результат -- адрес объекта.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (l.addr >= 1) & IsLinear(g, l.ty) & (bytes >= 1)
    pre 22: Types.Kind(g.c.types, l.ty) = Types.KPointer
    post 60: result = g.temps
    modifies: g^, g.out^, g.glob^
    example: new(p.next) -- call ptr @okc_xnew(i64 16, ptr @okc.layout.7)
*)
procedure Make*(g: IrCtx.Gen; n: integer; var l: IrLoc.Loc; bytes: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (l.addr >= 1) & IsLinear(g, l.ty) & (bytes >= 1), 21);
  assert(Types.Kind(g.c.types, l.ty) = Types.KPointer, 22);
  IrLayout.Layout(g, l.ty); result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "call ptr @okc_xnew(i64 "); IrCtx.T(g, bytes);
  IrCtx.S(g, ", ptr @okc.layout."); IrCtx.I(g, l.ty); IrCtx.S(g, ")"); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Make;

(*@ purpose: Записать новое значение p в место l первого аргумента вызова n (new): место,
      которое не отслеживает компилятор, должно быть пусто (X-9).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (l.addr >= 1) & IsLinear(g, l.ty) & (p >= 1)
    modifies: g^, g.out^
    example: new(p.next) -- проверка p.next = nil, затем запись
*)
procedure Fill*(g: IrCtx.Gen; n: integer; var l: IrLoc.Loc; p: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (l.addr >= 1) & IsLinear(g, l.ty) & (p >= 1), 21);
  IrLinear.Put(g, l, p, ~IrLinear.Tracked(g, Ast.Child(g.c.tree, n, 1)), IrCtx.Line(g, n))
end Fill;
(*@ purpose: Номер сообщения типа ty в контракте конца канала типа et.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (et >= 1) & (Types.Kind(g.c.types, et) = Types.KEndpoint)
    post 60: result >= -1
    modifies: -
    example: для e: client of P и сообщения GetReq -- 0
*)
procedure Index*(g: IrCtx.Gen; et, ty: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((et >= 1) & (Types.Kind(g.c.types, et) = Types.KEndpoint), 21);
  result := IrLayout.MsgIndex(g, Types.Base(g.c.types, et), ty);
  assert(result >= -1, 60);
  return result
end Index;

(*@ purpose: Дописать последние аргументы вызова рантайма: имя модуля и строку line.
    pre 20: (g # nil) & (line >= 0)
    modifies: g.out^
    example: , ptr @"M.%name", i32 12
*)
procedure Where*(g: IrCtx.Gen; line: integer);
begin
  assert((g # nil) & (line >= 0), 20);
  IrCtx.S(g, ", ptr @"); IrCtx.S(g, 22X); IrCtx.S(g, g.modName); IrCtx.S(g, ".%name");
  IrCtx.S(g, 22X); IrCtx.S(g, ", i32 "); IrCtx.I(g, line)
end Where;

(*@ purpose: Принять из конца e сообщение номер idx в место l обозначения a (место, которое
      не отслеживает компилятор, должно быть пусто); результат -- i1: сообщение принято.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (e >= 1) & (idx >= 0) & (l.addr >= 1) & Ast.IsNode(g.c.tree, a)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: receive(c, r) -- call ptr @okc_receive(...), запись в r, icmp ne ptr
*)
procedure Receive*(g: IrCtx.Gen; e, idx: integer; var l: IrLoc.Loc; a, line: integer): integer;
  var result, m: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((e >= 1) & (idx >= 0) & (l.addr >= 1) & Ast.IsNode(g.c.tree, a), 21);
  m := IrCtx.Temp(g);
  IrCtx.Def(g, m); IrCtx.S(g, "call ptr @okc_receive(ptr "); IrCtx.T(g, e); IrCtx.S(g, ", i32 ");
  IrCtx.I(g, idx); Where(g, line); IrCtx.S(g, ")"); IrCtx.Ln(g);
  IrLinear.Put(g, l, m, ~IrLinear.Tracked(g, a), line);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "icmp ne ptr "); IrCtx.T(g, m); IrCtx.S(g, ", null");
  IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Receive;

(*@ purpose: connect (isAccept ложно) или accept: конец в место l, имя -- место name; результат
      -- i1: соединено.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (l.addr >= 1) & (name.addr >= 1) & (Types.Kind(g.c.types, l.ty) = Types.KEndpoint)
    post 60: result = g.temps
    modifies: g^, g.out^, g.glob^
    example: connect(c, "store")
*)
procedure Bind(g: IrCtx.Gen; var l, name: IrLoc.Loc; isAccept, check: boolean;
    line: integer): integer;
  var result, n, v, ct: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((l.addr >= 1) & (name.addr >= 1) & (Types.Kind(g.c.types, l.ty) = Types.KEndpoint), 21);
  ct := Types.Base(g.c.types, l.ty); IrLayout.Contract(g, ct);
  n := IrLoc.Len(g, name, 0); v := IrCtx.Temp(g);
  IrCtx.Def(g, v);
  if isAccept then IrCtx.S(g, "call ptr @okc_accept(ptr @okc.contract.")
  else IrCtx.S(g, "call ptr @okc_connect(ptr @okc.contract.")
  end;
  IrCtx.I(g, ct); IrCtx.S(g, ", ptr "); IrCtx.T(g, name.addr); IrCtx.S(g, ", i64 ");
  IrCtx.T(g, n); Where(g, line); IrCtx.S(g, ")"); IrCtx.Ln(g);
  IrLinear.Put(g, l, v, check, line);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "icmp ne ptr "); IrCtx.T(g, v); IrCtx.S(g, ", null");
  IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Bind;

(*@ purpose: channel(c, s): новый канал контракта концов, концы -- в места c и s.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (count = 2) & (count <= len(args))
    modifies: g^, g.out^, g.glob^
    example: channel(c, s) -- call ptr @okc_channel, call ptr @okc_peer
*)
procedure Channel(g: IrCtx.Gen; n: integer; var args: array of IrLoc.Loc; count: integer);
  var c, s, ct, a: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (count = 2) & (count <= len(args)), 21);
  ct := Types.Base(g.c.types, args[0].ty); IrLayout.Contract(g, ct);
  c := IrCtx.Temp(g);
  IrCtx.Def(g, c); IrCtx.S(g, "call ptr @okc_channel(ptr @okc.contract."); IrCtx.I(g, ct);
  IrCtx.S(g, ")"); IrCtx.Ln(g);
  s := IrCtx.Temp(g);
  IrCtx.Def(g, s); IrCtx.S(g, "call ptr @okc_peer(ptr "); IrCtx.T(g, c); IrCtx.S(g, ")");
  IrCtx.Ln(g);
  a := Ast.Child(g.c.tree, n, 1);
  IrLinear.Put(g, args[0], c, ~IrLinear.Tracked(g, a), IrCtx.Line(g, n));
  IrLinear.Put(g, args[1], s, ~IrLinear.Tracked(g, Ast.Next(g.c.tree, a)), IrCtx.Line(g, n))
end Channel;

(*@ purpose: dispose или операция каналов id (узел вызова n) по вычисленным аргументам: места
      у приёмных аргументов и у dispose, иначе значения (сообщение send уже перенесено);
      результат -- i1 у функций, 0 у процедур.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (count >= 1) & (count <= len(args))
    pre 22: (id = Predef.BDispose) or (id = Predef.BChannel) or (id = Predef.BSend)
      or (id >= Predef.BReceive)
    post 60: (result >= 0) & (result <= g.temps)
    modifies: g^, g.out^, g.glob^
    example: send(c, q) -- call void @okc_send(ptr, i32 0, ptr, ...)
*)
procedure Emit*(g: IrCtx.Gen; id, n: integer; var args: array of IrLoc.Loc;
    count: integer): integer;
  var result, line, v, a: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (count >= 1) & (count <= len(args)), 21);
  assert((id = Predef.BDispose) or (id = Predef.BChannel) or (id = Predef.BSend)
    or (id >= Predef.BReceive), 22);
  result := 0; line := IrCtx.Line(g, n); a := Ast.Next(g.c.tree, Ast.Child(g.c.tree, n, 1));
  if id = Predef.BDispose then   (* освободить со всем, чем владеет; в место -- nil *)
    IrLinear.Free(g, IrLoc.Load(g, args[0]), args[0].ty);
    IrLoc.Store(g, args[0], IrCtx.Const(g, args[0].ty, 0))
  elsif id = Predef.BChannel then Channel(g, n, args, count)
  elsif id = Predef.BSend then
    IrCtx.Ins(g, "call void @okc_send(ptr "); IrCtx.T(g, args[0].val); IrCtx.S(g, ", i32 ");
    IrCtx.I(g, Index(g, args[0].ty, args[1].ty));
    IrCtx.S(g, ", ptr "); IrCtx.T(g, args[1].val); Where(g, line); IrCtx.S(g, ")"); IrCtx.Ln(g)
  elsif id = Predef.BReceive then
    result := Receive(g, args[0].val, Index(g, args[0].ty, args[1].ty), args[1], a, line)
  elsif id = Predef.BClosed then
    v := IrCtx.Temp(g);
    IrCtx.Def(g, v); IrCtx.S(g, "call i32 @okc_closed(ptr "); IrCtx.T(g, args[0].val);
    Where(g, line); IrCtx.S(g, ")"); IrCtx.Ln(g);
    result := IrCtx.Temp(g);
    IrCtx.Def(g, result); IrCtx.S(g, "icmp ne i32 "); IrCtx.T(g, v); IrCtx.S(g, ", 0"); IrCtx.Ln(g)
  else
    result := Bind(g, args[0], args[1], id = Predef.BAccept,
      ~IrLinear.Tracked(g, Ast.Child(g.c.tree, n, 1)), line)
  end;
  assert((result >= 0) & (result <= g.temps), 60);
  return result
end Emit;

end IrChan.
