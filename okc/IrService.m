(*@ module: IrService
    kind: lib
    purpose: Сервис в IR (PROCESSES.md, раздел 6.2): описатель сервиса, заглушки процедур в
      программе клиента и функция выполнения запросов в программе сервера.
    note: Экспортированная процедура номер i (по порядку описаний) -- запрос i и ответ
      N + i контракта rest Ready: Req0 -> Busy0, ...; Busy_i: Rep_i -> Ready. Запрос и ответ --
      один блок обменной кучи: запись { параметры по порядку, результат } (V-1: всё копией).
      Заглушка заполняет блок, вызывает okc_svc_call и копирует обратно var-параметры и
      результат; если сервис недоступен -- пишет errUnavailable в err (V-7). Сервер
      (okc_svc_serve) вызывает @"M.%dispatch"(i, блок): процедура получает значения из блока,
      а var-параметры -- адресами полей блока, и блок уходит ответом. Описатель
      @"M.%svc" = { контракт (как @okc.contract), путь /svc/M (или из клаузы path заголовка,
      V-15), N, dispatch или null, кэш
      соединения, @okc_state, @okc_state_fp (у сервера) }; раскладки блоков @"M.%lay.i" без
      ссылок. Состояние (V-11): @"M.%state"(буфер, op) копирует переменные модуля в буфер
      (op = 1), из буфера (op = 0) или только считает байты (op = 2) и возвращает конец.
*)
module IrService;

import Ast, IrBuf, IrCtx, IrLayout, IrLoc, IrProc, Types;

const
  MaxProcs = 256;    (* наибольшее число экспортированных процедур сервиса *)
  MaxParams = 64;    (* наибольшее число параметров процедуры сервиса *)
  NameBuf = 32;      (* имя errUnavailable короче *)
  PathLen = 80;      (* путь /svc/ и имя модуля (IrCtx.NameLen) *)

(*@ purpose: Дописать в g.out имя служебного глобального объекта модуля: @"M.%suffix".
    pre 20: (g # nil) & (g.c # nil)
    modifies: g.out^
    example: Sym(g, "svc") для модуля Store -- @"Store.%svc"
*)
procedure Sym(g: IrCtx.Gen; suffix: array of char);
begin
  assert((g # nil) & (g.c # nil), 20);
  IrCtx.S(g, "@"); IrCtx.S(g, 22X); IrCtx.S(g, g.modName); IrCtx.S(g, ".%");
  IrCtx.S(g, suffix); IrCtx.S(g, 22X)
end Sym;

(*@ purpose: Описание d -- экспортированная процедура (процедура сервиса).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, d)
    modifies: -
    example: для procedure Get* -- true
*)
procedure IsProc(g: IrCtx.Gen; d: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, d), 21);
  result := (Ast.Kind(g.c.tree, d) = Ast.NProcDecl) & (Ast.Val(g.c.tree, d) = 1)
    & (IrCtx.ObjOf(g, d) >= 1) & (IrCtx.TypeOf(g, d) >= 1);
  return result
end IsProc;

(*@ purpose: Процедуры сервиса модуля root по порядку: их узлы в procs, число -- результат.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    post 60: (result >= 0) & (result <= MaxProcs)
    modifies: procs
    example: для сервиса Store с Get и Put -- 2
*)
procedure Procs(g: IrCtx.Gen; root: integer; var procs: array of integer): integer;
  var result, d: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  result := 0; d := Ast.Child(g.c.tree, root, 1);
  (*@ invariant -: procs[0 .. result) -- процедуры сервиса среди описаний до d
      variant: root - d
  *)
  while (d # Ast.NoNode) & (d < root) & (result < MaxProcs) & (result < len(procs)) do
    if IsProc(g, d) then procs[result] := d; inc(result) end;
    d := Ast.Next(g.c.tree, d)
  end;
  assert((result >= 0) & (result <= MaxProcs), 60);
  return result
end Procs;

(*@ purpose: Тип t передаётся значением, а не адресом (не запись и не массив).
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для integer -- true
*)
procedure IsScalar(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := (Types.Kind(g.c.types, t) # Types.KArray) & (Types.Kind(g.c.types, t) # Types.KRecord);
  return result
end IsScalar;

(*@ purpose: Дописать в g.out тип блока сообщения процедуры с сигнатурой sig: { параметры,
      результат }.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (sig >= 1) & (Types.Kind(g.c.types, sig) = Types.KProc)
    modifies: g.out^
    example: для procedure Get(key: Key; var v, err: integer) -- { [32 x i8], i32, i32 }
*)
procedure Msg(g: IrCtx.Gen; sig: integer);
  var k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((sig >= 1) & (Types.Kind(g.c.types, sig) = Types.KProc), 21);
  IrCtx.S(g, "{ ");
  for k := 0 to Types.MemberCount(g.c.types, sig) - 1 do
    if k > 0 then IrCtx.S(g, ", ") end;
    IrCtx.M(g, Types.MemberType(g.c.types, sig, k))
  end;
  if Types.Base(g.c.types, sig) # Types.NoType then
    if Types.MemberCount(g.c.types, sig) > 0 then IrCtx.S(g, ", ") end;
    IrCtx.M(g, Types.Base(g.c.types, sig))
  elsif Types.MemberCount(g.c.types, sig) = 0 then IrCtx.S(g, "i8")
  end;
  IrCtx.S(g, " }")
end Msg;

(*@ purpose: Временное -- адрес поля k блока m (временное; 0 -- параметр %m) процедуры sig.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (sig >= 1) & (Types.Kind(g.c.types, sig) = Types.KProc) & (k >= 0) & (m >= 0)
    post 60: result >= 1
    modifies: g^, g.out^
    example: getelementptr { i32, i32 }, ptr %t.3, i32 0, i32 1
*)
procedure Field(g: IrCtx.Gen; sig, m, k: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((sig >= 1) & (Types.Kind(g.c.types, sig) = Types.KProc) & (k >= 0) & (m >= 0), 21);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "getelementptr "); Msg(g, sig); IrCtx.S(g, ", ptr ");
  if m = 0 then IrCtx.S(g, "%m") else IrCtx.T(g, m) end;
  IrCtx.S(g, ", i32 0, i32 "); IrCtx.I(g, k); IrCtx.Ln(g);
  assert(result >= 1, 60);
  return result
end Field;

(*@ purpose: Временное -- адрес из параметра %prefix.o (%p или %v).
    pre 20: (g # nil) & (o >= 1)
    post 60: result >= 1
    modifies: g^, g.out^
    example: getelementptr i8, ptr %v.7, i64 0
*)
procedure Addr(g: IrCtx.Gen; prefix: array of char; o: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (o >= 1), 20);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "getelementptr i8, ptr %"); IrCtx.S(g, prefix);
  IrCtx.S(g, "."); IrCtx.I(g, o); IrCtx.S(g, ", i64 0"); IrCtx.Ln(g);
  assert(result >= 1, 60);
  return result
end Addr;

(*@ purpose: Отпечаток контракта сервиса (N-7): строение сигнатур процедур procs[0 .. n).
    pre 20: (g # nil) & (g.c # nil) & (n >= 0) & (n <= len(procs))
    post 60: result > 0
    modifies: -
    example: у клиента и сервера одного сервиса -- одно число
*)
procedure Print(g: IrCtx.Gen; var procs: array of integer; n: integer): longint;
  var result: longint; h: IrLayout.Print; i, k, sig: integer;
begin
  assert((g # nil) & (g.c # nil) & (n >= 0) & (n <= len(procs)), 20);
  IrLayout.Init(h); IrLayout.Mix(h, n);
  for i := 0 to n - 1 do
    sig := IrCtx.TypeOf(g, procs[i]);
    IrLayout.Mix(h, Types.MemberCount(g.c.types, sig));
    for k := 0 to Types.MemberCount(g.c.types, sig) - 1 do
      IrLayout.Mix(h, Types.MemberFlag(g.c.types, sig, k));
      IrLayout.Sig(g, Types.MemberType(g.c.types, sig, k), h, IrLayout.SigDepth)
    end;
    if Types.Base(g.c.types, sig) = Types.NoType then IrLayout.Mix(h, 0)
    else IrLayout.Sig(g, Types.Base(g.c.types, sig), h, IrLayout.SigDepth)
    end
  end;
  result := IrLayout.Seal(h);
  assert(result > 0, 60);
  return result
end Print;

(*@ purpose: Дописать в g.out таблицу переходов контракта сервиса из n процедур: из Ready
      (0) запрос i ведёт в Busy_i (i + 1), из Busy_i ответ n + i -- в Ready.
    pre 20: (g # nil) & (g.c # nil) & (n >= 0)
    modifies: g.out^
    example: для n = 1 -- [4 x i32] [i32 2, i32 0, i32 0, i32 1]
*)
procedure Next(g: IrCtx.Gen; n: integer);
  var s, m: integer;
begin
  assert((g # nil) & (g.c # nil) & (n >= 0), 20);
  Sym(g, "next"); IrCtx.S(g, " = internal constant ["); IrCtx.I(g, (n + 1) * 2 * n);
  IrCtx.S(g, " x i32] [");
  for s := 0 to n do
    for m := 0 to 2 * n - 1 do
      if s + m > 0 then IrCtx.S(g, ", ") end;
      IrCtx.S(g, "i32 ");
      if (s = 0) & (m < n) then IrCtx.I(g, m + 2)
      elsif (s > 0) & (m = n + s - 1) then IrCtx.I(g, 1)
      else IrCtx.I(g, 0)
      end
    end
  end;
  IrCtx.S(g, "]"); IrCtx.Ln(g)
end Next;

(*@ purpose: Дописать в prog описатель сервиса модуля root (у сервера -- с функцией выполнения
      запросов, serving) и раскладки блоков.
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    modifies: g^, g.out^, prog^
    example: @"Store.%svc" = internal global { ... } для сервиса Store
*)
procedure Describe(g: IrCtx.Gen; root: integer; serving: boolean; prog: IrBuf.Buf);
  var procs: array MaxProcs of integer; n, i, k: integer; path: array PathLen of char;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  n := Procs(g, root, procs);
  IrBuf.Clear(g.out);
  if IrCtx.Path(g, root, path) then
    k := 0;
    (*@ invariant -: path[0 .. k) -- знаки имени из клаузы path
        variant: len(path) - k
    *)
    while (k < len(path) - 1) & (path[k] # 0X) do inc(k) end
  else
    path := "/svc/"; k := 5;
    (*@ invariant -: path[0 .. k) -- "/svc/" и начало имени модуля
        variant: len(path) - k
    *)
    while (k < len(path) - 1) & (g.modName[k - 5] # 0X) do path[k] := g.modName[k - 5]; inc(k) end
  end;
  path[k] := 0X;
  Sym(g, "path"); IrCtx.S(g, " = private unnamed_addr constant ["); IrCtx.I(g, k + 1);
  IrCtx.S(g, " x i8] "); IrBuf.Quoted(g.out, path, k); IrCtx.Ln(g);
  Next(g, n);
  for i := 0 to n - 1 do
    IrCtx.S(g, "@"); IrCtx.S(g, 22X); IrCtx.S(g, g.modName); IrCtx.S(g, ".%lay."); IrCtx.I(g, i);
    IrCtx.S(g, 22X); IrCtx.S(g, " = internal global { i32, i32, i32, i32, i32, [0 x i32] } ");
    IrCtx.S(g, "{ i32 0, i32 ptrtoint (ptr getelementptr (");
    Msg(g, IrCtx.TypeOf(g, procs[i]));
    IrCtx.S(g, ", ptr null, i64 1) to i32), i32 0, i32 0, i32 0, [0 x i32] zeroinitializer }");
    IrCtx.Ln(g)
  end;
  Sym(g, "svc");
  IrCtx.S(g, " = internal global { i32, i32, ptr, i64, ptr, i32, ptr, ptr, ptr, ptr } { i32 ");
  IrCtx.I(g, n + 1); IrCtx.S(g, ", i32 "); IrCtx.I(g, 2 * n); IrCtx.S(g, ", ptr "); Sym(g, "next");
  IrCtx.S(g, ", i64 "); IrCtx.I(g, Print(g, procs, n)); IrCtx.S(g, ", ptr "); Sym(g, "path");
  IrCtx.S(g, ", i32 "); IrCtx.I(g, n); IrCtx.S(g, ", ptr ");
  if serving then
    Sym(g, "dispatch"); IrCtx.S(g, ", ptr null, ptr @okc_state, ptr @okc_state_fp }")
  else IrCtx.S(g, "null, ptr null, ptr null, ptr null }")
  end;
  IrCtx.Ln(g);
  IrBuf.Move(prog, g.out)
end Describe;

(*@ purpose: Значение константы errUnavailable модуля root (V-2; 0, если её нет).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    modifies: -
    example: для const errUnavailable* = 9 -- 9
*)
procedure Unavailable(g: IrCtx.Gen; root: integer): longint;
  var result: longint; d, e, k: integer; name: array NameBuf of char;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  result := 0; d := Ast.Child(g.c.tree, root, 1);
  (*@ invariant -: result -- значение errUnavailable среди описаний до d или 0
      variant: root - d
  *)
  while (d # Ast.NoNode) & (d < root) do
    k := Ast.Str(g.c.tree, d); e := Ast.Child(g.c.tree, d, 0);
    if (Ast.Kind(g.c.tree, d) = Ast.NConstDecl) & (k >= 0)
        & (Ast.StringLength(g.c.tree, k) < len(name)) & (e # Ast.NoNode) then
      Ast.GetString(g.c.tree, k, name);
      if (name = "errUnavailable") & IrCtx.IsConst(g, e) then result := IrCtx.Value(g, e) end
    end;
    d := Ast.Next(g.c.tree, d)
  end;
  return result
end Unavailable;

(*@ purpose: Скопировать параметры процедуры n (сигнатура sig) в блок m (back -- только
      var-параметры, из блока обратно); результат -- объект последнего параметра (err).
    pre 20: (g # nil) & (g.c # nil) & (m >= 1)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NProcDecl)
    modifies: g^, g.out^
    example: Pack(g, n, sig, m, false) перед okc_svc_call
*)
procedure Pack(g: IrCtx.Gen; n, sig, m: integer; back: boolean): integer;
  var result, p, k, o, t, f, v: integer; byVar: boolean;
begin
  assert((g # nil) & (g.c # nil) & (m >= 1), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NProcDecl), 21);
  result := 0; k := 0; f := 0; p := Ast.Child(g.c.tree, n, 0);
  (*@ invariant -: параметры 0 .. k - 1 (узлы до p) скопированы
      variant: n - p
  *)
  while (p # Ast.NoNode) & (p < n) & (k < Types.MemberCount(g.c.types, sig)) do
    if Ast.Kind(g.c.tree, p) = Ast.NParam then
      o := IrCtx.ObjOf(g, p); t := Types.MemberType(g.c.types, sig, k); result := o;
      byVar := Types.MemberFlag(g.c.types, sig, k) = 1;
      if byVar or ~back then f := Field(g, sig, m, k) end;
      if byVar & back then IrLoc.Copy(g, Addr(g, "v", o), f, IrLoc.Size(g, t))
      elsif byVar then IrLoc.Copy(g, f, Addr(g, "v", o), IrLoc.Size(g, t))
      elsif back then (* значение не возвращается *)
      elsif ~IsScalar(g, t) then IrLoc.Copy(g, f, Addr(g, "p", o), IrLoc.Size(g, t))
      elsif Types.Kind(g.c.types, t) = Types.TBool then
        v := IrCtx.Temp(g);
        IrCtx.Def(g, v); IrCtx.S(g, "zext i1 %p."); IrCtx.I(g, o); IrCtx.S(g, " to i8");
        IrCtx.Ln(g);
        IrCtx.Ins(g, "store i8 "); IrCtx.T(g, v); IrCtx.S(g, ", ptr "); IrCtx.T(g, f); IrCtx.Ln(g)
      else
        IrCtx.Ins(g, "store "); IrCtx.M(g, t); IrCtx.S(g, " %p."); IrCtx.I(g, o);
        IrCtx.S(g, ", ptr "); IrCtx.T(g, f); IrCtx.Ln(g)
      end;
      inc(k)
    end;
    p := Ast.Next(g.c.tree, p)
  end;
  return result
end Pack;

(*@ purpose: Временное -- значение типа t, загруженное из поля f (boolean -- в i1).
    pre 20: (g # nil) & (g.c # nil) & (t >= 1) & (f >= 1)
    post 60: result >= 1
    modifies: g^, g.out^
    example: load i32, ptr %t.5
*)
procedure Load(g: IrCtx.Gen; t, f: integer): integer;
  var result, v: integer;
begin
  assert((g # nil) & (g.c # nil) & (t >= 1) & (f >= 1), 20);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result); IrCtx.S(g, "load "); IrCtx.M(g, t); IrCtx.S(g, ", ptr "); IrCtx.T(g, f);
  IrCtx.Ln(g);
  if Types.Kind(g.c.types, t) = Types.TBool then
    v := result; result := IrCtx.Temp(g);
    IrCtx.Def(g, result); IrCtx.S(g, "trunc i8 "); IrCtx.T(g, v); IrCtx.S(g, " to i1"); IrCtx.Ln(g)
  end;
  assert(result >= 1, 60);
  return result
end Load;

(*@ purpose: Заглушка процедуры сервиса n (номер i): запрос, ответ, err = unavail при отказе.
    pre 20: (g # nil) & (g.c # nil) & (prog # nil) & (i >= 0)
    pre 21: Ast.IsNode(g.c.tree, n) & IsProc(g, n)
    modifies: g^, g.out^, g.entry^, g.glob^, prog^
    example: define internal void @"Store.Get"(...) с вызовом okc_svc_call
*)
procedure Stub(g: IrCtx.Gen; n, i: integer; unavail: longint; prog: IrBuf.Buf);
  var sig, rt, m, r, ok, yes, no, err, v: integer;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil) & (i >= 0), 20);
  assert(Ast.IsNode(g.c.tree, n) & IsProc(g, n), 21);
  sig := IrCtx.TypeOf(g, n); rt := Types.Base(g.c.types, sig);
  IrProc.Begin(g, rt); IrProc.Header(g, n, false); IrBuf.Move(prog, g.out);
  m := IrCtx.Temp(g);
  IrCtx.Def(g, m); IrCtx.S(g, "call ptr @okc_xnew(i64 ptrtoint (ptr getelementptr (");
  Msg(g, sig); IrCtx.S(g, ", ptr null, i64 1) to i64), ptr @"); IrCtx.S(g, 22X);
  IrCtx.S(g, g.modName); IrCtx.S(g, ".%lay."); IrCtx.I(g, i); IrCtx.S(g, 22X); IrCtx.S(g, ")");
  IrCtx.Ln(g);
  err := Pack(g, n, sig, m, false);
  r := IrCtx.Temp(g);
  IrCtx.Def(g, r); IrCtx.S(g, "call ptr @okc_svc_call(ptr "); Sym(g, "svc"); IrCtx.S(g, ", i32 ");
  IrCtx.I(g, i); IrCtx.S(g, ", ptr "); IrCtx.T(g, m); IrCtx.S(g, ", ptr "); Sym(g, "name");
  IrCtx.S(g, ", i32 "); IrCtx.I(g, IrCtx.Line(g, n)); IrCtx.S(g, ")"); IrCtx.Ln(g);
  ok := IrCtx.Temp(g);
  IrCtx.Def(g, ok); IrCtx.S(g, "icmp ne ptr "); IrCtx.T(g, r); IrCtx.S(g, ", null"); IrCtx.Ln(g);
  yes := IrCtx.Label(g); no := IrCtx.Label(g);
  IrCtx.CondBr(g, ok, yes, no); IrCtx.Place(g, yes);
  err := Pack(g, n, sig, r, true);
  v := 0;
  if rt # Types.NoType then v := Load(g, rt, Field(g, sig, r, Types.MemberCount(g.c.types, sig)))
  end;
  IrCtx.Ins(g, "call void @okc_dispose(ptr "); IrCtx.T(g, r); IrCtx.S(g, ")"); IrCtx.Ln(g);
  IrCtx.Pop(g);
  if rt = Types.NoType then IrCtx.Ins(g, "ret void")
  else IrCtx.Ins(g, "ret "); IrCtx.V(g, rt); IrCtx.S(g, " "); IrCtx.T(g, v)
  end;
  IrCtx.Ln(g); IrCtx.Term(g); IrCtx.Place(g, no);
  if err > 0 then
    IrCtx.Ins(g, "store i32 "); IrCtx.I(g, unavail); IrCtx.S(g, ", ptr %v."); IrCtx.I(g, err);
    IrCtx.Ln(g)
  end;
  IrCtx.Pop(g);
  if rt = Types.NoType then IrCtx.Ins(g, "ret void")
  else IrCtx.Ins(g, "ret "); IrCtx.V(g, rt); IrCtx.S(g, " zeroinitializer")
  end;
  IrCtx.Ln(g); IrCtx.Term(g);
  IrProc.Finish(g, prog, IrCtx.Line(g, n))
end Stub;

(*@ purpose: Модуль root -- сервис в программе клиента: описатель и заглушки процедур.
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    modifies: g^, g.out^, g.entry^, g.glob^, prog^
    example: Client(g, root, prog) для импортированного сервиса Store
*)
procedure Client*(g: IrCtx.Gen; root: integer; prog: IrBuf.Buf);
  var procs: array MaxProcs of integer; n, i: integer; unavail: longint;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  Describe(g, root, false, prog);
  n := Procs(g, root, procs); unavail := Unavailable(g, root);
  for i := 0 to n - 1 do Stub(g, procs[i], i, unavail, prog) end
end Client;

(*@ purpose: Вызов процедуры сервиса n (номер i) в функции выполнения: аргументы из блока
      %m, результат -- в блок.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & IsProc(g, n)
    modifies: g^, g.out^
    example: call void @"Store.Put"(ptr %t.3, i32 %t.5, ptr %t.6)
*)
procedure Call(g: IrCtx.Gen; n: integer);
  var sig, rt, k, t, r: integer; args: array MaxParams of integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & IsProc(g, n), 21);
  sig := IrCtx.TypeOf(g, n); rt := Types.Base(g.c.types, sig);
  for k := 0 to Types.MemberCount(g.c.types, sig) - 1 do
    t := Types.MemberType(g.c.types, sig, k); args[k] := Field(g, sig, 0, k);
    if (Types.MemberFlag(g.c.types, sig, k) # 1) & IsScalar(g, t) then
      args[k] := Load(g, t, args[k])
    end
  end;
  IrCtx.Ins(g, "store i32 15, ptr @okc_svc_entry"); IrCtx.Ln(g);   (* IrCtx.TrapPre, V-6 *)
  r := 0;
  if rt = Types.NoType then IrCtx.Ins(g, "call void ")
  else r := IrCtx.Temp(g); IrCtx.Def(g, r); IrCtx.S(g, "call "); IrCtx.V(g, rt); IrCtx.S(g, " ")
  end;
  IrLoc.Global(g, IrCtx.ObjOf(g, n)); IrCtx.S(g, "(");
  for k := 0 to Types.MemberCount(g.c.types, sig) - 1 do
    t := Types.MemberType(g.c.types, sig, k);
    if k > 0 then IrCtx.S(g, ", ") end;
    if (Types.MemberFlag(g.c.types, sig, k) # 1) & IsScalar(g, t) then IrCtx.V(g, t)
    else IrCtx.S(g, "ptr")
    end;
    IrCtx.S(g, " "); IrCtx.T(g, args[k])
  end;
  IrCtx.S(g, ")"); IrCtx.Ln(g);
  if r > 0 then
    t := Field(g, sig, 0, Types.MemberCount(g.c.types, sig));
    if Types.Kind(g.c.types, rt) = Types.TBool then
      k := r; r := IrCtx.Temp(g);
      IrCtx.Def(g, r); IrCtx.S(g, "zext i1 "); IrCtx.T(g, k); IrCtx.S(g, " to i8"); IrCtx.Ln(g)
    end;
    IrCtx.Ins(g, "store "); IrCtx.M(g, rt); IrCtx.S(g, " "); IrCtx.T(g, r); IrCtx.S(g, ", ptr ");
    IrCtx.T(g, t); IrCtx.Ln(g)
  end
end Call;

(*@ purpose: Модуль root -- корень программы-сервера: описатель и функция выполнения
      запросов @"M.%dispatch"(i, блок).
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    modifies: g^, g.out^, g.entry^, g.glob^, prog^
    example: Server(g, root, prog) для корня Store
*)
procedure Server*(g: IrCtx.Gen; root: integer; prog: IrBuf.Buf);
  var procs, labels: array MaxProcs of integer; n, i, other: integer;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  Describe(g, root, true, prog);
  n := Procs(g, root, procs);
  IrProc.Begin(g, 0);
  IrCtx.S(g, "define internal void "); Sym(g, "dispatch");
  IrCtx.S(g, "(i32 %i, ptr %m) noredzone {");
  IrCtx.Ln(g); IrBuf.Move(prog, g.out);
  other := IrCtx.Label(g);
  for i := 0 to n - 1 do labels[i] := IrCtx.Label(g) end;
  IrCtx.Ins(g, "switch i32 %i, label %L."); IrCtx.I(g, other); IrCtx.S(g, " [");
  for i := 0 to n - 1 do
    IrCtx.S(g, " i32 "); IrCtx.I(g, i); IrCtx.S(g, ", label %L."); IrCtx.I(g, labels[i])
  end;
  IrCtx.S(g, " ]"); IrCtx.Ln(g); IrCtx.Term(g);
  for i := 0 to n - 1 do
    IrCtx.Place(g, labels[i]); Call(g, procs[i]); IrCtx.Pop(g);
    IrCtx.Ins(g, "ret void"); IrCtx.Ln(g); IrCtx.Term(g)
  end;
  IrCtx.Place(g, other);
  IrProc.Finish(g, prog, 0)
end Server;

(*@ purpose: Значение типа t можно сохранить копией байтов (нет указателей, процедур, концов
      каналов; глубина вложенности до depth).
    pre 20: (g # nil) & (g.c # nil) & (depth >= 0)
    variant: depth
    modifies: -
    example: для array 4 of record x: integer end -- true
*)
procedure Flat(g: IrCtx.Gen; t, depth: integer): boolean;
  var result: boolean; k, f: integer;
begin
  assert((g # nil) & (g.c # nil) & (depth >= 0), 20);
  k := Types.Kind(g.c.types, t);
  result := (t >= 1) & (k # Types.KPointer) & (k # Types.KProc) & (k # Types.KEndpoint)
    & (k # Types.KContract) & (depth > 0);
  if result & (k = Types.KArray) then result := Flat(g, Types.Base(g.c.types, t), depth - 1)
  elsif result & (k = Types.KRecord) then
    result := (Types.Base(g.c.types, t) = Types.NoType)
      or Flat(g, Types.Base(g.c.types, t), depth - 1);
    f := 0;
    (*@ invariant -: поля 0 .. f - 1 учтены в result
        variant: Types.MemberCount(g.c.types, t) - f
    *)
    while result & (f < Types.MemberCount(g.c.types, t)) do
      result := Flat(g, Types.MemberType(g.c.types, t, f), depth - 1); inc(f)
    end
  end;
  return result
end Flat;

(*@ purpose: Скопировать переменную модуля d (тип t) между буфером %b.k и её местом по op
      и продвинуть буфер: %b.(k + 1).
    pre 20: (g # nil) & (g.c # nil) & (k >= 0) & (t >= 1)
    modifies: g^, g.out^
    example: call void @llvm.memmove.p0.p0.i64(ptr %t.4, ptr %t.5, i64 %t.6, i1 false)
*)
procedure Var(g: IrCtx.Gen; d, t, k: integer);
  var dst, src, n: integer;
begin
  assert((g # nil) & (g.c # nil) & (k >= 0) & (t >= 1), 20);
  dst := IrCtx.Temp(g);
  IrCtx.Def(g, dst); IrCtx.S(g, "select i1 %save, ptr %b."); IrCtx.I(g, k); IrCtx.S(g, ", ptr ");
  IrLoc.Global(g, IrCtx.ObjOf(g, d)); IrCtx.Ln(g);
  src := IrCtx.Temp(g);
  IrCtx.Def(g, src); IrCtx.S(g, "select i1 %save, ptr "); IrLoc.Global(g, IrCtx.ObjOf(g, d));
  IrCtx.S(g, ", ptr %b."); IrCtx.I(g, k); IrCtx.Ln(g);
  n := IrCtx.Temp(g);
  IrCtx.Def(g, n); IrCtx.S(g, "select i1 %count, i64 0, i64 ptrtoint (ptr getelementptr (");
  IrCtx.M(g, t); IrCtx.S(g, ", ptr null, i64 1) to i64)"); IrCtx.Ln(g);
  IrCtx.Ins(g, "call void @llvm.memmove.p0.p0.i64(ptr "); IrCtx.T(g, dst); IrCtx.S(g, ", ptr ");
  IrCtx.T(g, src); IrCtx.S(g, ", i64 "); IrCtx.T(g, n); IrCtx.S(g, ", i1 false)"); IrCtx.Ln(g);
  IrCtx.Ins(g, "%b."); IrCtx.I(g, k + 1); IrCtx.S(g, " = getelementptr i8, ptr %b.");
  IrCtx.I(g, k); IrCtx.S(g, ", i64 ptrtoint (ptr getelementptr ("); IrCtx.M(g, t);
  IrCtx.S(g, ", ptr null, i64 1) to i64)"); IrCtx.Ln(g)
end Var;

(*@ purpose: Функция состояния модуля root в программе сервера (V-11): @"M.%state"(%b.0, op)
      копирует переменные модуля; результат -- отпечаток их типов или -1, если какую-то
      переменную нельзя сохранить копией байтов.
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    post 60: result >= -1
    modifies: g^, g.out^, g.entry^, g.glob^, prog^
    example: State(g, root, prog) для модуля Store -- отпечаток keys, vals, n
*)
procedure State*(g: IrCtx.Gen; root: integer; prog: IrBuf.Buf): longint;
  var result: longint; d, t, k: integer; h: IrLayout.Print; flat: boolean;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  IrProc.Begin(g, 0); g.gcOn := false;   (* без кадра: функция не выделяет память *)
  IrCtx.S(g, "define internal ptr "); Sym(g, "state");
  IrCtx.S(g, "(ptr %b.0, i32 %op) noredzone {");
  IrCtx.Ln(g); IrBuf.Move(prog, g.out);
  IrCtx.Ins(g, "%save = icmp eq i32 %op, 1"); IrCtx.Ln(g);
  IrCtx.Ins(g, "%count = icmp eq i32 %op, 2"); IrCtx.Ln(g);
  IrLayout.Init(h); flat := true; k := 0; d := Ast.Child(g.c.tree, root, 1);
  (*@ invariant -: переменные до d (k штук) скопированы и учтены в h
      variant: root - d
  *)
  while (d # Ast.NoNode) & (d < root) do
    t := IrCtx.TypeOf(g, d);
    if (Ast.Kind(g.c.tree, d) = Ast.NVarDecl) & (t >= 1) then
      flat := flat & Flat(g, t, 16); IrLayout.Sig(g, t, h, IrLayout.SigDepth);
      Var(g, d, t, k); inc(k)
    end;
    d := Ast.Next(g.c.tree, d)
  end;
  IrCtx.Ins(g, "ret ptr %b."); IrCtx.I(g, k); IrCtx.Ln(g); IrCtx.Term(g);
  IrCtx.Ins(g, "unreachable"); IrCtx.Ln(g);
  IrBuf.Str(prog, "entry:"); IrBuf.Ln(prog);
  IrBuf.Move(prog, g.entry); IrBuf.Move(prog, g.out);
  IrBuf.Str(prog, "}"); IrBuf.Ln(prog);
  if flat then result := IrLayout.Seal(h) else result := -1 end;
  assert(result >= -1, 60);
  return result
end State;

end IrService.
