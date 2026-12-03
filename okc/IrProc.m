(*@ module: IrProc
    kind: lib
    purpose: Функции IR: процедуры модуля, тело модуля, объявления процедур стандартных модулей.
    note: Функция собирается так: заголовок сразу пишется в текст программы prog, затем в
      g.out генерируются копирование параметров-значений, обнуление локальных переменных и
      тело, а команды alloca копятся в g.entry (IrCtx.Slot, IrCtx.Alloca). Finish дописывает в
      prog блок entry (alloca и кадр теневого стека сборщика, IrCtx.Frame), текст g.out и
      отложенные глобальные описания g.glob. Переменные и параметры-значения с указателями
      вносятся в кадр (IrLoc.Root) сразу после того, как получили начальное значение.
*)
module IrProc;

import Ast, IrBuf, IrCall, IrCtx, IrLoc, IrNode, IrStmt;

(*@ purpose: Начать функцию: пустые g.out, g.entry; тип результата rt; кадр теневого стека
      ещё пуст.
    pre 20: (g # nil) & (rt >= 0)
    post 60: (IrBuf.Length(g.out) = 0) & (IrBuf.Length(g.entry) = 0) & (g.resType = rt)
    modifies: g^, g.out^, g.entry^
    example: Begin(g, 0) перед телом модуля
*)
procedure Begin*(g: IrCtx.Gen; rt: integer);
begin
  assert((g # nil) & (rt >= 0), 20);
  IrBuf.Clear(g.out); IrBuf.Clear(g.entry); g.resType := rt;
  g.gcOn := true; g.gcSlots := 0; g.gcVars := 0;
  assert((IrBuf.Length(g.out) = 0) & (IrBuf.Length(g.entry) = 0) & (g.resType = rt), 60)
end Begin;

(*@ purpose: Закончить функцию: возврат из процедуры или ловушка "нет return" (строка line)
      у функции; дописать в prog блок entry с кадром теневого стека, тело и отложенные
      описания.
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: line >= 0
    post 60: (IrBuf.Length(g.out) = 0) & (IrBuf.Length(g.entry) = 0)
    modifies: g^, g.out^, g.entry^, g.glob^, prog^
    example: Finish(g, prog, 0) после тела модуля
*)
procedure Finish*(g: IrCtx.Gen; prog: IrBuf.Buf; line: integer);
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(line >= 0, 21);
  if g.resType = 0 then IrStmt.Exit(g) else IrCtx.Trap(g, IrCtx.TrapNoReturn, 0, line) end;
  IrCtx.Ins(g, "unreachable"); IrCtx.Ln(g); IrCtx.Frame(g);
  IrBuf.Str(prog, "entry:"); IrBuf.Ln(prog);
  IrBuf.Move(prog, g.entry); IrBuf.Move(prog, g.out);
  IrBuf.Str(prog, "}"); IrBuf.Ln(prog);
  IrBuf.Move(prog, g.glob);
  assert((IrBuf.Length(g.out) = 0) & (IrBuf.Length(g.entry) = 0), 60)
end Finish;

(*@ purpose: Число элементов открытого массива l: произведение длин (временное i64).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (l.dims >= 1) & (l.dims <= IrLoc.MaxDims)
    post 60: (result >= 1) & (result <= g.temps)
    modifies: g^, g.out^
    example: для array of array of P с длинами 3 и 4 -- 12
*)
procedure Count(g: IrCtx.Gen; var l: IrLoc.Loc): integer;
  var result, k, prev: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((l.dims >= 1) & (l.dims <= IrLoc.MaxDims), 21);
  result := l.lens[0];
  for k := 1 to l.dims - 1 do
    prev := result; result := IrCtx.Temp(g);
    IrCtx.Def(g, result); IrCtx.S(g, "mul i64 "); IrCtx.T(g, prev); IrCtx.S(g, ", ");
    IrCtx.T(g, l.lens[k]); IrCtx.Ln(g)
  end;
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end Count;

(*@ purpose: Скопировать параметр-значение открытого массива o типа t в стек (alloca
      переменной длины %v.o).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (t >= 1) & (IrNode.OpenDims(g, t) >= 1)
    pre 22: IrNode.OpenDims(g, t) <= IrLoc.MaxDims
    modifies: g^, g.out^
    example: procedure P(s: array of char) -- копия s в стеке P
*)
procedure CopyOpen(g: IrCtx.Gen; o, t: integer);
  var k, n, dst: integer; l: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (t >= 1) & (IrNode.OpenDims(g, t) >= 1), 21);
  assert(IrNode.OpenDims(g, t) <= IrLoc.MaxDims, 22);
  IrLoc.Clear(l); l.ty := t; l.dims := IrNode.OpenDims(g, t);
  l.addr := IrCtx.Temp(g);
  IrCtx.Def(g, l.addr); IrCtx.S(g, "getelementptr i8, ptr %p."); IrCtx.I(g, o);
  IrCtx.S(g, ", i64 0"); IrCtx.Ln(g);
  for k := 0 to l.dims - 1 do
    l.lens[k] := IrCtx.Temp(g);
    IrCtx.Def(g, l.lens[k]); IrCtx.S(g, "add i64 %v."); IrCtx.I(g, o); IrCtx.S(g, ".l");
    IrCtx.I(g, k); IrCtx.S(g, ", 0"); IrCtx.Ln(g)
  end;
  n := IrLoc.Bytes(g, l);
  IrCtx.Ins(g, "%v."); IrCtx.I(g, o); IrCtx.S(g, " = alloca i8, i64 "); IrCtx.T(g, n);
  IrCtx.S(g, ", align 16"); IrCtx.Ln(g);
  dst := IrCtx.Temp(g);
  IrCtx.Def(g, dst); IrCtx.S(g, "getelementptr i8, ptr %v."); IrCtx.I(g, o); IrCtx.S(g, ", i64 0");
  IrCtx.Ln(g);
  IrLoc.Copy(g, dst, l.addr, n);
  IrLoc.Root(g, o, t, Count(g, l))
end CopyOpen;

(*@ purpose: Параметр-значение o (открытый массив) без копии: %v.o -- адрес %p.o.
    pre 20: (g # nil) & (g.c # nil) & (o >= 1)
    modifies: g^, g.out^
    example: procedure Length(s: array of char) -- %v.s = getelementptr i8, ptr %p.s, i64 0
*)
procedure Share(g: IrCtx.Gen; o: integer);
begin
  assert((g # nil) & (g.c # nil) & (o >= 1), 20);
  IrCtx.Ins(g, "%v."); IrCtx.I(g, o); IrCtx.S(g, " = getelementptr i8, ptr %p."); IrCtx.I(g, o);
  IrCtx.S(g, ", i64 0"); IrCtx.Ln(g)
end Share;

(*@ purpose: Место %v.o для параметра-значения o типа t (запись, массив или скаляр) и
      копирование в него входного %p.o.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (t >= 1) & (IrNode.OpenDims(g, t) = 0)
    modifies: g^, g.out^, g.entry^
    example: procedure P(x: integer) -- store i32 %p.5, ptr %v.5
*)
procedure CopyFixed(g: IrCtx.Gen; o, t: integer);
  var v, dst, src: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (t >= 1) & (IrNode.OpenDims(g, t) = 0), 21);
  IrCtx.Alloca(g, o, t);
  if IrNode.IsScalar(g, t) then
    if IrNode.IsBool(g, t) then
      v := IrCtx.Temp(g);
      IrCtx.Def(g, v); IrCtx.S(g, "zext i1 %p."); IrCtx.I(g, o); IrCtx.S(g, " to i8"); IrCtx.Ln(g);
      IrCtx.Ins(g, "store i8 "); IrCtx.T(g, v)
    else IrCtx.Ins(g, "store "); IrCtx.M(g, t); IrCtx.S(g, " %p."); IrCtx.I(g, o)
    end;
    IrCtx.S(g, ", ptr %v."); IrCtx.I(g, o); IrCtx.Ln(g)
  else
    dst := IrCtx.Temp(g);
    IrCtx.Def(g, dst); IrCtx.S(g, "getelementptr i8, ptr %v."); IrCtx.I(g, o);
    IrCtx.S(g, ", i64 0"); IrCtx.Ln(g);
    src := IrCtx.Temp(g);
    IrCtx.Def(g, src); IrCtx.S(g, "getelementptr i8, ptr %p."); IrCtx.I(g, o);
    IrCtx.S(g, ", i64 0"); IrCtx.Ln(g);
    IrLoc.Copy(g, dst, src, IrLoc.Size(g, t))
  end;
  IrLoc.Root(g, o, t, 0)
end CopyFixed;

(*@ purpose: Обнулённая локальная переменная o типа t (%v.o).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (t >= 1) & (IrNode.OpenDims(g, t) = 0)
    modifies: g^, g.out^, g.entry^
    example: var a: array 10 of integer -- alloca и memset
*)
procedure Local(g: IrCtx.Gen; o, t: integer);
  var n, dst: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (t >= 1) & (IrNode.OpenDims(g, t) = 0), 21);
  IrCtx.Alloca(g, o, t);
  n := IrLoc.Size(g, t);
  dst := IrCtx.Temp(g);
  IrCtx.Def(g, dst); IrCtx.S(g, "getelementptr i8, ptr %v."); IrCtx.I(g, o);
  IrCtx.S(g, ", i64 0"); IrCtx.Ln(g);
  IrCtx.Ins(g, "call void @llvm.memset.p0.i64(ptr "); IrCtx.T(g, dst); IrCtx.S(g, ", i8 0, i64 ");
  IrCtx.T(g, n); IrCtx.S(g, ", i1 false)"); IrCtx.Ln(g);
  IrLoc.Root(g, o, t, 0)
end Local;

(*@ purpose: Дописать в g.out заголовок функции процедуры n ("define internal" или
      "declare" для isDecl) с параметрами.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (IrCtx.ObjOf(g, n) >= 1) & (IrCtx.TypeOf(g, n) >= 1)
    modifies: g^, g.out^
    example: define internal i32 @"M.F"(i32 %p.7) {
*)
procedure Header*(g: IrCtx.Gen; n: integer; isDecl: boolean);
  var p, count: integer; objs: array IrCall.MaxArgs of integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (IrCtx.ObjOf(g, n) >= 1) & (IrCtx.TypeOf(g, n) >= 1), 21);
  count := 0; p := Ast.Child(g.c.tree, n, 0);
  (*@ invariant -: objs[0..count) -- объекты параметров до p
      variant: n - p
  *)
  while (p # Ast.NoNode) & (p < n) & (count < len(objs)) do
    if Ast.Kind(g.c.tree, p) = Ast.NParam then objs[count] := IrCtx.ObjOf(g, p); inc(count) end;
    p := Ast.Next(g.c.tree, p)
  end;
  if isDecl then count := 0; IrCtx.S(g, "declare ") else IrCtx.S(g, "define internal ") end;
  IrCall.Result(g, IrCtx.TypeOf(g, n)); IrCtx.S(g, " "); IrLoc.Global(g, IrCtx.ObjOf(g, n));
  IrCall.Params(g, IrCtx.TypeOf(g, n), objs, count);
  if ~isDecl then IrCtx.S(g, " noredzone") end;   (* прерывание в ядре пишет в стек *)
  if g.system & ~isDecl then (* Y-3 *)
    IrCtx.S(g, " "); IrCtx.S(g, 22X); IrCtx.S(g, "no-builtins"); IrCtx.S(g, 22X)
  end;
  if ~isDecl then IrCtx.S(g, " {") end;
  IrCtx.Ln(g)
end Header;

(*@ purpose: Объявление процедуры n стандартного модуля (её код -- в рантайме).
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (IrCtx.ObjOf(g, n) >= 1) & (IrCtx.TypeOf(g, n) >= 1)
    modifies: g^, g.out^, prog^
    example: declare void @"Out.Int"(i32, i32)
*)
procedure Declare*(g: IrCtx.Gen; n: integer; prog: IrBuf.Buf);
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (IrCtx.ObjOf(g, n) >= 1) & (IrCtx.TypeOf(g, n) >= 1), 21);
  IrBuf.Clear(g.out);
  Header(g, n, true);
  IrBuf.Move(prog, g.out)
end Declare;

(*@ purpose: Начало процедуры сервиса в программе сервера (V-6): если её вызвал сервер по
      запросу клиента (@okc_svc_entry = TrapPre), нарушение её предусловий -- ловушка
      TrapPre, иначе обычная; признак сбрасывается, чтобы вложенные вызовы были обычными.
    pre 20: (g # nil) & (g.c # nil)
    post 60: g.preKind >= 1
    modifies: g^, g.out^
    example: %t.1 = load i32, ptr @okc_svc_entry; ...; %t.2 = or i32 %t.1, 1
*)
procedure Entry(g: IrCtx.Gen);
  var k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  k := IrCtx.Temp(g);
  IrCtx.Def(g, k); IrCtx.S(g, "load i32, ptr @okc_svc_entry"); IrCtx.Ln(g);
  IrCtx.Ins(g, "store i32 0, ptr @okc_svc_entry"); IrCtx.Ln(g);
  g.preKind := IrCtx.Temp(g);
  IrCtx.Def(g, g.preKind); IrCtx.S(g, "or i32 "); IrCtx.T(g, k); IrCtx.S(g, ", 1"); IrCtx.Ln(g);
  assert(g.preKind >= 1, 60)
end Entry;

(*@ purpose: Функция процедуры n: параметры, локальные переменные, тело.
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NProcDecl)
    pre 22: (IrCtx.ObjOf(g, n) >= 1) & (IrCtx.TypeOf(g, n) >= 1)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^, prog^
    example: Proc(g, узел procedure P, prog)
*)
procedure Proc*(g: IrCtx.Gen; n: integer; prog: IrBuf.Buf);
  var p, o, t: integer;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NProcDecl), 21);
  assert((IrCtx.ObjOf(g, n) >= 1) & (IrCtx.TypeOf(g, n) >= 1), 22);
  Begin(g, IrNode.ResultOf(g, IrCtx.TypeOf(g, n)));
  Header(g, n, false); IrBuf.Move(prog, g.out);
  if g.serving & (Ast.Val(g.c.tree, n) = 1) then Entry(g) end;
  p := Ast.Child(g.c.tree, n, 0);
  (*@ invariant -: параметры-значения до p скопированы
      variant: n - p
  *)
  while (p # Ast.NoNode) & (p < n) do
    o := IrCtx.ObjOf(g, p); t := IrCtx.TypeOf(g, p);
    if (Ast.Kind(g.c.tree, p) # Ast.NParam) or (Ast.Val(g.c.tree, p) = 1) then (* var *)
    elsif ~IrCall.NeedsCopy(g, n, o) then Share(g, o)
    elsif IrNode.OpenDims(g, t) > 0 then CopyOpen(g, o, t)
    else CopyFixed(g, o, t)
    end;
    p := Ast.Next(g.c.tree, p)
  end;
  p := Ast.Child(g.c.tree, n, 2);
  (*@ invariant -: локальные переменные до p описаны
      variant: n - p
  *)
  while (p # Ast.NoNode) & (p < n) do
    if Ast.Kind(g.c.tree, p) = Ast.NVarDecl then Local(g, IrCtx.ObjOf(g, p), IrCtx.TypeOf(g, p))
    end;
    p := Ast.Next(g.c.tree, p)
  end;
  g.proc := n;
  IrStmt.Seq(g, n, Ast.Child(g.c.tree, n, 3));
  Finish(g, prog, IrCtx.Line(g, n));
  g.proc := 0; g.preKind := 0
end Proc;

(*@ purpose: Закончить тело модуля root: операторы тела и конец функции (заголовок и
      начальный код уже записаны).
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^, prog^
    example: Body(g, root, prog) после описания @"M.%init"
*)
procedure Body*(g: IrCtx.Gen; root: integer; prog: IrBuf.Buf);
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  IrStmt.Seq(g, root, Ast.Child(g.c.tree, root, 2));
  Finish(g, prog, 0)
end Body;

(*@ purpose: Внести глобальную переменную описания d в таблицу корней сборщика, если в ней
      есть указатели: { ptr, ptr, i64 } { адрес, описатель типа, 1 }.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, d) & (IrCtx.ObjOf(g, d) >= 1) & (IrCtx.TypeOf(g, d) >= 1)
    modifies: g^, g.roots^, g.glob^
    example: Root(g, узел var root: P) -- { ptr, ptr, i64 } { ptr @"M.root", ptr @okc.gc.5, i64 1 }
*)
procedure Root*(g: IrCtx.Gen; d: integer);
  var save: IrBuf.Buf; t: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, d) & (IrCtx.ObjOf(g, d) >= 1) & (IrCtx.TypeOf(g, d) >= 1), 21);
  t := IrCtx.TypeOf(g, d);
  if IrLoc.HasPtr(g, t) then
    save := g.out; g.out := g.roots;
    if g.nroots > 0 then IrCtx.S(g, ", ") end;
    IrCtx.S(g, "{ ptr, ptr, i64 } { ptr "); IrLoc.Global(g, IrCtx.ObjOf(g, d));
    IrCtx.S(g, ", ptr "); IrLoc.Desc(g, t); IrCtx.S(g, ", i64 1 }");
    g.out := save; inc(g.nroots)
  end
end Root;

end IrProc.
