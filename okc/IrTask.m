(*@ module: IrTask
    kind: lib
    purpose: Операторы spawn и select в IR (PROCESSES.md, разделы 4.2 и 4.4).
    note: spawn P(a, b) копирует аргументы в окружение -- блок okc_new по 8 байт на аргумент
      (параметры задачи -- скаляры, K-18) -- и передаёт okc_spawn функцию-переходник
      @okc.task.n (n -- узел spawn): она читает аргументы из окружения и вызывает P.
      Переходник выводится в g.glob (IrCtx.Divert). select складывает концы альтернатив и
      номера ожидаемых сообщений (-1 у closed) в массивы на стеке; okc_select возвращает
      номер готовой альтернативы или -1 (ветвь else). Сообщение готовой альтернативы
      receive(e, m) принимается после выбора (IrChan.Receive). Альтернатива receive отличается
      от closed вторым аргументом.
*)
module IrTask;

import Ast, IrCall, IrChan, IrCtx, IrExpr, IrLoc, IrNode;

type
  (* генерация списка операторов first узла-владельца n *)
  Body* = procedure (g: IrCtx.Gen; n, first: integer);

(*@ purpose: Адрес элемента k размера width байт массива base (временное значение-адрес).
    pre 20: g # nil
    pre 21: (base >= 1) & (k >= 0) & ((width = 4) or (width = 8))
    post 60: result = g.temps
    modifies: g^, g.out^
    example: %t.5 = getelementptr i64, ptr %t.4, i64 1
*)
procedure Cell(g: IrCtx.Gen; base, k, width: integer): integer;
  var result: integer;
begin
  assert(g # nil, 20);
  assert((base >= 1) & (k >= 0) & ((width = 4) or (width = 8)), 21);
  result := IrCtx.Temp(g);
  IrCtx.Def(g, result);
  if width = 4 then IrCtx.S(g, "getelementptr i32, ptr ") else IrCtx.S(g, "getelementptr i64, ptr ")
  end;
  IrCtx.T(g, base); IrCtx.S(g, ", i64 "); IrCtx.I(g, k); IrCtx.Ln(g);
  assert(result = g.temps, 60);
  return result
end Cell;

(*@ purpose: Вывести в g.glob переходник @okc.task.n задачи spawn n: читает count аргументов
      процедуры o с сигнатурой sig из окружения и вызывает её.
    pre 20: (g # nil) & (g.c # nil) & (g.held = nil)
    pre 21: (n >= 1) & (o >= 1) & (sig >= 1) & (count >= 0)
    modifies: g^, g.glob^
    example: define internal void @okc.task.12(ptr %t.1) { ... call void @"M.P"(...) ... }
*)
procedure Thunk(g: IrCtx.Gen; n, o, sig, count: integer);
  var env, k, ft, v, r: integer; args: IrCall.Args;
begin
  assert((g # nil) & (g.c # nil) & (g.held = nil), 20);
  assert((n >= 1) & (o >= 1) & (sig >= 1) & (count >= 0), 21);
  IrCtx.Divert(g);
  env := IrCtx.Temp(g);
  IrCtx.S(g, "define internal void @okc.task."); IrCtx.I(g, n); IrCtx.S(g, "(ptr ");
  IrCtx.T(g, env); IrCtx.S(g, ") noredzone {"); IrCtx.Ln(g);
  IrCall.Clear(args);
  (*@ invariant -: аргументы 0 .. k - 1 прочитаны в args
      variant: count - k
  *)
  for k := 0 to count - 1 do
    ft := IrNode.FormalType(g, sig, k); v := Cell(g, env, k, 8); r := IrCtx.Temp(g);
    IrCtx.Def(g, r); IrCtx.S(g, "load "); IrCtx.V(g, ft); IrCtx.S(g, ", ptr "); IrCtx.T(g, v);
    IrCtx.Ln(g);
    IrCall.Add(args, IrCall.KValue, ft, r)
  end;
  v := IrCall.Emit(g, o, 0, sig, args);
  IrCtx.Ins(g, "ret void"); IrCtx.Ln(g); IrCtx.S(g, "}"); IrCtx.Ln(g); IrCtx.Ln(g);
  IrCtx.Restore(g)
end Thunk;

(*@ purpose: spawn n: окружение с аргументами (линейные переносятся) и запуск задачи.
    pre 20: (g # nil) & (g.c # nil) & (g.held = nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NSpawn)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: spawn Worker(s) -- s в окружение, s := nil, call void @okc_spawn
*)
procedure Spawn*(g: IrCtx.Gen; n: integer);
  var callee, sig, a, k, ft, v, p, env: integer;
begin
  assert((g # nil) & (g.c # nil) & (g.held = nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NSpawn), 21);
  callee := Ast.Child(g.c.tree, n, 0); sig := IrCtx.TypeOf(g, callee);
  k := IrNode.Formals(g, sig); env := 0;
  if k > 0 then
    env := IrCtx.Temp(g);
    IrCtx.Def(g, env); IrCtx.S(g, "call ptr @okc_new(i64 "); IrCtx.I(g, 8 * k); IrCtx.S(g, ")");
    IrCtx.Ln(g)
  end;
  k := 0; a := Ast.Child(g.c.tree, n, 1);
  (*@ invariant -: аргументы до a (их k) записаны в окружение
      variant: n - a
  *)
  while a # Ast.NoNode do
    ft := IrNode.FormalType(g, sig, k);
    if IrNode.IsLinear(g, ft) then v := IrExpr.Take(g, a) else v := IrExpr.Scalar(g, a, ft) end;
    p := Cell(g, env, k, 8);
    IrCtx.Ins(g, "store "); IrCtx.V(g, ft); IrCtx.S(g, " "); IrCtx.T(g, v); IrCtx.S(g, ", ptr ");
    IrCtx.T(g, p); IrCtx.Ln(g);
    inc(k); a := Ast.Next(g.c.tree, a)
  end;
  Thunk(g, n, IrCtx.ObjOf(g, callee), sig, k);
  IrCtx.Ins(g, "call void @okc_spawn(ptr @okc.task."); IrCtx.I(g, n); IrCtx.S(g, ", ptr ");
  if env = 0 then IrCtx.S(g, "null") else IrCtx.T(g, env) end;
  IrCtx.S(g, ")"); IrCtx.Ln(g)
end Spawn;

(*@ purpose: Номер сообщения, которого ждёт альтернатива alt: у receive(e, m) -- номер типа
      m в контракте e, у closed(e) -- -1.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, alt) & (Ast.Kind(g.c.tree, alt) = Ast.NAlt)
    post 60: result >= -1
    modifies: -
    example: для receive(e, req) с первым сообщением контракта Req -- 0
*)
procedure Wanted(g: IrCtx.Gen; alt: integer): integer;
  var result, e, m: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, alt) & (Ast.Kind(g.c.tree, alt) = Ast.NAlt), 21);
  e := Ast.Child(g.c.tree, alt, 1); m := Ast.Next(g.c.tree, e); result := -1;
  if m # Ast.NoNode then result := IrChan.Index(g, IrCtx.TypeOf(g, e), IrCtx.TypeOf(g, m)) end;
  assert(result >= -1, 60);
  return result
end Wanted;

(*@ purpose: Записать концы альтернатив select n в массив ends, их сообщения -- в idxs;
      результат -- число альтернатив.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NSelectStmt)
    pre 22: (ends >= 1) & (idxs >= 1)
    post 60: result >= 0
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: для двух альтернатив -- 2
*)
procedure Fill(g: IrCtx.Gen; n, ends, idxs: integer): integer;
  var result, alt, v, p: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NSelectStmt), 21);
  assert((ends >= 1) & (idxs >= 1), 22);
  result := 0; alt := Ast.Child(g.c.tree, n, 0);
  (*@ invariant -: альтернативы до alt (их result) записаны
      variant: n - alt
  *)
  while alt # Ast.NoNode do
    v := IrExpr.Value(g, Ast.Child(g.c.tree, alt, 1)); p := Cell(g, ends, result, 8);
    IrCtx.Ins(g, "store ptr "); IrCtx.T(g, v); IrCtx.S(g, ", ptr "); IrCtx.T(g, p); IrCtx.Ln(g);
    p := Cell(g, idxs, result, 4);
    IrCtx.Ins(g, "store i32 "); IrCtx.I(g, Wanted(g, alt)); IrCtx.S(g, ", ptr "); IrCtx.T(g, p);
    IrCtx.Ln(g);
    inc(result); alt := Ast.Next(g.c.tree, alt)
  end;
  assert(result >= 0, 60);
  return result
end Fill;

(*@ purpose: Число альтернатив select n.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NSelectStmt)
    post 60: result >= 0
    modifies: -
    example: для select | receive(a, m): ... | closed(a): ... else end -- 2
*)
procedure Count(g: IrCtx.Gen; n: integer): integer;
  var result, alt: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NSelectStmt), 21);
  result := 0; alt := Ast.Child(g.c.tree, n, 0);
  (*@ invariant -: до alt -- result альтернатив
      variant: n - alt
  *)
  while alt # Ast.NoNode do inc(result); alt := Ast.Next(g.c.tree, alt) end;
  assert(result >= 0, 60);
  return result
end Count;

(*@ purpose: Начало ветви альтернативы alt номер k: при выборе r = k -- принять сообщение
      (у receive; конец -- элемент k массива ends); результат -- метка проверки следующей
      альтернативы (её блок ещё не начат).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, alt) & (Ast.Kind(g.c.tree, alt) = Ast.NAlt)
    pre 22: (r >= 1) & (ends >= 1) & (k >= 0)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: | receive(e, m): ... -- icmp eq i32 r, k; br; okc_receive в m
*)
procedure Choose(g: IrCtx.Gen; alt, r, ends, k: integer): integer;
  var result, c, yes, e, m, v: integer; l: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, alt) & (Ast.Kind(g.c.tree, alt) = Ast.NAlt), 21);
  assert((r >= 1) & (ends >= 1) & (k >= 0), 22);
  c := IrCtx.Temp(g); yes := IrCtx.Label(g); result := IrCtx.Label(g);
  IrCtx.Def(g, c); IrCtx.S(g, "icmp eq i32 "); IrCtx.T(g, r); IrCtx.S(g, ", "); IrCtx.I(g, k);
  IrCtx.Ln(g);
  IrCtx.CondBr(g, c, yes, result); IrCtx.Place(g, yes);
  m := Ast.Next(g.c.tree, Ast.Child(g.c.tree, alt, 1));
  if m # Ast.NoNode then
    v := Cell(g, ends, k, 8); e := IrCtx.Temp(g);
    IrCtx.Def(g, e); IrCtx.S(g, "load ptr, ptr "); IrCtx.T(g, v); IrCtx.Ln(g);
    IrExpr.Loc(g, m, l);
    v := IrChan.Receive(g, e, Wanted(g, alt), l, m, IrCtx.Line(g, alt))
  end;
  return result
end Choose;

(*@ purpose: select n: выбор готовой альтернативы (okc_select), её ветвь или ветвь else;
      операторы ветвей генерирует body.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NSelectStmt)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: select | closed(e): x := 1 else x := 2 end
*)
procedure Select*(g: IrCtx.Gen; n: integer; body: Body);
  var count, ends, idxs, r, alt, k, done, no: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NSelectStmt), 21);
  count := Count(g, n);
  ends := IrCtx.Space(g, 8 * count + 8); idxs := IrCtx.Space(g, 4 * count + 4);
  count := Fill(g, n, ends, idxs);
  r := IrCtx.Temp(g);
  IrCtx.Def(g, r); IrCtx.S(g, "call i32 @okc_select(i32 "); IrCtx.I(g, count);
  IrCtx.S(g, ", ptr "); IrCtx.T(g, ends); IrCtx.S(g, ", ptr "); IrCtx.T(g, idxs);
  IrChan.Where(g, IrCtx.Line(g, n)); IrCtx.S(g, ")"); IrCtx.Ln(g);
  done := IrCtx.Label(g); k := 0; alt := Ast.Child(g.c.tree, n, 0);
  (*@ invariant -: ветви альтернатив до alt (их k) выведены
      variant: n - alt
  *)
  while alt # Ast.NoNode do
    no := Choose(g, alt, r, ends, k);
    body(g, alt, Ast.Child(g.c.tree, alt, 2));
    IrCtx.Br(g, done); IrCtx.Place(g, no);
    inc(k); alt := Ast.Next(g.c.tree, alt)
  end;
  body(g, n, Ast.Child(g.c.tree, n, 1));
  IrCtx.Place(g, done)
end Select;

end IrTask.
