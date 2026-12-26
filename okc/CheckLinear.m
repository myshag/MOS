(*@ module: CheckLinear
    kind: lib
    purpose: Проверка владения линейными указателями в процедуре (PROCESSES.md, раздел 3.3):
      X-5 (результат функции не теряется), X-7 (принимающее место пусто), X-8 (в конце
      процедуры отслеживаемые места пусты), X-10 (место после var-аргумента может владеть).
    note: Отслеживаемые места -- локальные переменные и параметры-значения линейного указателя.
      Состояние места -- "может владеть" (true) или "пусто" (false). Ветви объединяются по
      "или"; цикл повторяется без сообщений до неподвижной точки, затем проходится ещё раз с
      сообщениями (так ошибка в теле цикла сообщается один раз). После return состояние --
      все места пусты: путь закончился, на объединение он не влияет. Проверка вызывается
      только для процедуры без ошибок: типы всех узлов известны.
*)
module CheckLinear;

import Ast, CheckCtx, Predef, Sem, Symbols, TypeRel, Types;

const
  MaxTracked = 64;    (* отслеживаемых мест в одной процедуре *)

type
  State = record
    own: array MaxTracked of boolean    (* место может владеть объектом *)
  end;
  Flow = pointer to FlowDesc;
  FlowDesc = record
    c: CheckCtx.Ctx;
    n: integer;                          (* отслеживаемые места 0 .. n - 1 *)
    objs, decls: array MaxTracked of integer;   (* объект места и узел его описания *)
    quiet: boolean                       (* не сообщать: проход до неподвижной точки *)
  end;

(*@ purpose: Сообщить об ошибке msg в узле n, если сообщения не подавлены.
    pre 20: (f # nil) & (f.c # nil)
    modifies: f.c.diag^
*)
procedure Report(f: Flow; n: integer; msg: array of char);
begin
  assert((f # nil) & (f.c # nil), 20);
  if ~f.quiet then CheckCtx.Fail(f.c, n, msg) end
end Report;

(*@ purpose: Тип узла e -- линейный указатель.
    pre 20: (f # nil) & (f.c # nil)
    modifies: -
    example: для переменной l: Line -- истина
*)
procedure IsLin(f: Flow; e: integer): boolean;
  var result: boolean; t: integer;
begin
  assert((f # nil) & (f.c # nil), 20);
  t := Sem.TypeOf(f.c.sem, e);
  result := (t > Types.NoType) & (t < Types.Count(f.c.types))
    & TypeRel.IsLinearPtr(f.c.types, t);
  return result
end IsLin;

(*@ purpose: Номер отслеживаемого места, которое обозначает e (простое имя), или -1.
    pre 20: (f # nil) & (f.c # nil)
    post 60: (result >= -1) & (result < f.n)
    modifies: -
    example: для имени локальной переменной l: Line -- её номер
*)
procedure Slot(f: Flow; e: integer): integer;
  var result, o, k: integer;
begin
  assert((f # nil) & (f.c # nil), 20);
  result := -1;
  if (e # Ast.NoNode) & (Ast.Kind(f.c.tree, e) = Ast.NIdent) then
    o := Sem.ObjOf(f.c.sem, e);
    (*@ invariant -: места 0 .. k - 1 -- не объект o или result найден
        variant: f.n - k
    *)
    for k := 0 to f.n - 1 do
      if f.objs[k] = o then result := k end
    end
  end;
  assert((result >= -1) & (result < f.n), 60);
  return result
end Slot;

(*@ purpose: Объединить состояние b в a (место может владеть, если может хотя бы в одном).
    modifies: a
*)
procedure Join(var a: State; b: State);
  var k: integer;
begin
  (*@ invariant -: места 0 .. k - 1 объединены
      variant: MaxTracked - k
  *)
  for k := 0 to MaxTracked - 1 do a.own[k] := a.own[k] or b.own[k] end
end Join;

(*@ purpose: Состояния a и b совпадают.
    modifies: -
*)
procedure Same(a, b: State): boolean;
  var result: boolean; k: integer;
begin
  result := true;
  (*@ invariant -: места 0 .. k - 1 сравнены
      variant: MaxTracked - k
  *)
  for k := 0 to MaxTracked - 1 do result := result & (a.own[k] = b.own[k]) end;
  return result
end Same;

(*@ purpose: Все места пусты (путь закончился или начало).
    modifies: s
*)
procedure Clear(var s: State);
  var k: integer;
begin
  (*@ invariant -: места 0 .. k - 1 пусты
      variant: MaxTracked - k
  *)
  for k := 0 to MaxTracked - 1 do s.own[k] := false end
end Clear;

(*@ purpose: Обойти выражение e не в позиции переноса: найти вызовы и потерянные линейные
      результаты (X-5).
    pre 20: (f # nil) & (f.c # nil)
    modifies: f.c.diag^, s
    example: для F() # nil с линейным результатом F -- ошибка
*)
procedure ^ Expr(f: Flow; e: integer; var s: State);

(*@ purpose: Обойти список операторов n.
    pre 20: (f # nil) & (f.c # nil)
    modifies: f.c.diag^, s
    example: new(l); dispose(l) -- l в конце пуста
*)
procedure ^ Seq(f: Flow; n: integer; var s: State);

(*@ purpose: Обойти список выражений first (не перенос).
    pre 20: (f # nil) & (f.c # nil)
    modifies: f.c.diag^, s
*)
procedure Exprs(f: Flow; first: integer; var s: State);
begin
  assert((f # nil) & (f.c # nil), 20);
  (*@ invariant -: выражения списка до first обойдены
      variant: Ast.Count(f.c.tree) - first
  *)
  while first # Ast.NoNode do Expr(f, first, s); first := Ast.Next(f.c.tree, first) end
end Exprs;

(*@ purpose: Выражение e в позиции переноса (справа в присваивании, аргумент-значение,
      return): обойти его и опустошить отслеживаемое место-источник. Результат -- новое
      значение может владеть объектом (ложь у nil и у пустого места).
    pre 20: (f # nil) & (f.c # nil)
    modifies: f.c.diag^, s
    example: для q := p с владеющим p результат true, p становится пустым
*)
procedure ^ Move(f: Flow; e: integer; var s: State): boolean;

(*@ purpose: Аргумент a -- принимающее место (new, channel, receive, connect, accept): обойти
      его; отслеживаемое место должно быть пусто (X-7) и затем может владеть.
    pre 20: (f # nil) & (f.c # nil)
    pre 21: Ast.IsNode(f.c.tree, a)
    modifies: f.c.diag^, s
    example: new(l) для пустого l делает его владеющим
*)
procedure Fill(f: Flow; a: integer; var s: State);
  var k: integer;
begin
  assert((f # nil) & (f.c # nil), 20);
  assert(Ast.IsNode(f.c.tree, a), 21);
  Expr(f, a, s);
  k := Slot(f, a);
  if k >= 0 then (* иначе проверяемое место: при выполнении *)
    if s.own[k] then Report(f, a, "linear variable is not empty") end;
    s.own[k] := true
  end
end Fill;

(*@ purpose: Обойти аргументы вызова n встроенной id: new, channel, receive, connect и accept
      заполняют место, dispose опустошает, send переносит сообщение.
    pre 20: (f # nil) & (f.c # nil)
    pre 21: (id >= Predef.BAssert) & (id <= Predef.MaxBuiltin)
    modifies: f.c.diag^, s
    example: send(e, m) опустошает m
*)
procedure Builtin(f: Flow; n, id: integer; var s: State);
  var a, k: integer; own: boolean;
begin
  assert((f # nil) & (f.c # nil), 20);
  assert((id >= Predef.BAssert) & (id <= Predef.MaxBuiltin), 21);
  a := Ast.Child(f.c.tree, n, 1);
  if a = Ast.NoNode then (* аргументов нет *)
  elsif (id = Predef.BNew) or (id = Predef.BConnect) or (id = Predef.BAccept) then
    Fill(f, a, s); Exprs(f, Ast.Next(f.c.tree, a), s)
  elsif id = Predef.BChannel then Fill(f, a, s); Fill(f, Ast.Next(f.c.tree, a), s)
  elsif id = Predef.BReceive then Expr(f, a, s); Fill(f, Ast.Next(f.c.tree, a), s)
  elsif id = Predef.BSend then Expr(f, a, s); own := Move(f, Ast.Next(f.c.tree, a), s)
  elsif id = Predef.BDispose then
    Expr(f, a, s); k := Slot(f, a);
    if k >= 0 then s.own[k] := false end
  else Exprs(f, a, s)
  end
end Builtin;

(*@ purpose: Обойти аргумент a, соответствующий параметру номер k сигнатуры sig.
    pre 20: (f # nil) & (f.c # nil)
    modifies: f.c.diag^, s
    example: для var-параметра отслеживаемое место после вызова может владеть
*)
procedure Arg(f: Flow; a, sig, k: integer; var s: State);
  var slot: integer; own: boolean;
begin
  assert((f # nil) & (f.c # nil), 20);
  if (sig < 1) or (Types.Kind(f.c.types, sig) # Types.KProc)
      or (k >= Types.MemberCount(f.c.types, sig)) then Expr(f, a, s)
  elsif Types.MemberFlag(f.c.types, sig, k) = 1 then
    Expr(f, a, s); slot := Slot(f, a);
    if slot >= 0 then s.own[slot] := true end   (* X-10 *)
  elsif TypeRel.IsLinearPtr(f.c.types, Types.MemberType(f.c.types, sig, k)) then
    own := Move(f, a, s)
  else Expr(f, a, s)
  end
end Arg;

(*@ purpose: Обойти вызов n (NCall или NCallStmt): вызываемое и аргументы.
    pre 20: (f # nil) & (f.c # nil)
    pre 21: Ast.IsNode(f.c.tree, n)
    modifies: f.c.diag^, s
    example: P(l) с параметром-значением Line опустошает l
*)
procedure Call(f: Flow; n: integer; var s: State);
  var d, o, a, k, sig: integer;
begin
  assert((f # nil) & (f.c # nil), 20);
  assert(Ast.IsNode(f.c.tree, n), 21);
  d := Ast.Child(f.c.tree, n, 0); o := Sem.ObjOf(f.c.sem, d);
  if (o # Symbols.NoObj)
      & (Symbols.Get(f.c.syms, o, Symbols.FKind) = Symbols.OBuiltin) then
    Builtin(f, n, short(Symbols.Get(f.c.syms, o, Symbols.FAux)), s)
  else
    Expr(f, d, s); sig := Sem.TypeOf(f.c.sem, d);
    a := Ast.Child(f.c.tree, n, 1); k := 0;
    (*@ invariant -: аргументы 0 .. k - 1 обойдены
        variant: Ast.Count(f.c.tree) - a
    *)
    while a # Ast.NoNode do Arg(f, a, sig, k, s); a := Ast.Next(f.c.tree, a); inc(k) end
  end
end Call;

procedure Expr(f: Flow; e: integer; var s: State);
  var k: integer;
begin
  assert((f # nil) & (f.c # nil), 20);
  if e # Ast.NoNode then
    k := Ast.Kind(f.c.tree, e);
    if k = Ast.NCall then
      Call(f, e, s);
      if IsLin(f, e) then Report(f, e, "linear result is lost") end   (* X-5 *)
    elsif (k = Ast.NSelect) or (k = Ast.NDeref) or (k = Ast.NUnary) then
      Expr(f, Ast.Child(f.c.tree, e, 0), s)
    elsif k = Ast.NIndex then
      Expr(f, Ast.Child(f.c.tree, e, 0), s); Exprs(f, Ast.Child(f.c.tree, e, 1), s)
    elsif (k = Ast.NBinary) or (k = Ast.NElement) then
      Expr(f, Ast.Child(f.c.tree, e, 0), s); Expr(f, Ast.Child(f.c.tree, e, 1), s)
    elsif k = Ast.NSet then Exprs(f, Ast.Child(f.c.tree, e, 0), s)
    end
  end
end Expr;

procedure Move(f: Flow; e: integer; var s: State): boolean;
  var result: boolean; k: integer;
begin
  assert((f # nil) & (f.c # nil), 20);
  result := Ast.Kind(f.c.tree, e) # Ast.NNil;
  if Ast.Kind(f.c.tree, e) = Ast.NCall then Call(f, e, s)
  else
    Expr(f, e, s); k := Slot(f, e);
    if k >= 0 then result := s.own[k]; s.own[k] := false end
  end;
  return result
end Move;

(*@ purpose: Присваивание n.
    pre 20: (f # nil) & (f.c # nil)
    pre 21: Ast.IsNode(f.c.tree, n) & (Ast.Kind(f.c.tree, n) = Ast.NAssign)
    modifies: f.c.diag^, s
    example: q := p переносит владение из p в q; q должна быть пустой
*)
procedure Assign(f: Flow; n: integer; var s: State);
  var lhs, k: integer; own: boolean;
begin
  assert((f # nil) & (f.c # nil), 20);
  assert(Ast.IsNode(f.c.tree, n) & (Ast.Kind(f.c.tree, n) = Ast.NAssign), 21);
  lhs := Ast.Child(f.c.tree, n, 0);
  if IsLin(f, lhs) then
    own := Move(f, Ast.Child(f.c.tree, n, 1), s);
    Expr(f, lhs, s); k := Slot(f, lhs);
    if k >= 0 then
      if s.own[k] then Report(f, lhs, "linear variable is not empty") end;   (* X-7 *)
      s.own[k] := own
    end
  else Expr(f, Ast.Child(f.c.tree, n, 1), s); Expr(f, lhs, s)
  end
end Assign;

(*@ purpose: Конец пути (return или конец тела): все отслеживаемые места пусты (X-8);
      дальше путь не идёт.
    pre 20: (f # nil) & (f.c # nil)
    modifies: f.c.diag^, s
*)
procedure Exit(f: Flow; var s: State);
  var k: integer;
begin
  assert((f # nil) & (f.c # nil), 20);
  (*@ invariant -: места 0 .. k - 1 проверены
      variant: f.n - k
  *)
  for k := 0 to f.n - 1 do
    if s.own[k] then Report(f, f.decls[k], "linear variable may own an object at the end") end
  end;
  Clear(s)
end Exit;

(*@ purpose: Один проход тела цикла n вида k из состояния t в начале итерации; out --
      состояние на выходе из цикла, t -- в конце итерации.
    pre 20: (f # nil) & (f.c # nil)
    pre 21: Ast.IsNode(f.c.tree, n)
    modifies: f.c.diag^, t, out
*)
procedure Round(f: Flow; n, k: integer; var t, out: State);
begin
  assert((f # nil) & (f.c # nil), 20);
  assert(Ast.IsNode(f.c.tree, n), 21);
  if k = Ast.NRepeat then
    Seq(f, Ast.Child(f.c.tree, n, 0), t); Expr(f, Ast.Child(f.c.tree, n, 1), t); out := t
  elsif k = Ast.NWhile then
    Expr(f, Ast.Child(f.c.tree, n, 0), t); out := t; Seq(f, Ast.Child(f.c.tree, n, 1), t)
  else out := t; Seq(f, Ast.Child(f.c.tree, n, 3), t)
  end
end Round;

(*@ purpose: Цикл n (while, repeat, for): неподвижная точка без сообщений, затем проход с
      сообщениями; s -- состояние после цикла.
    pre 20: (f # nil) & (f.c # nil)
    pre 21: Ast.IsNode(f.c.tree, n)
    modifies: f.c.diag^, s
    example: while ... do new(l); dispose(l) end -- без ошибок
*)
procedure Loop(f: Flow; n: integer; var s: State);
  var head, t, next, out: State; k, i: integer; quiet, stable: boolean;
begin
  assert((f # nil) & (f.c # nil), 20);
  assert(Ast.IsNode(f.c.tree, n), 21);
  k := Ast.Kind(f.c.tree, n);
  if k = Ast.NFor then
    Expr(f, Ast.Child(f.c.tree, n, 0), s); Expr(f, Ast.Child(f.c.tree, n, 1), s);
    Expr(f, Ast.Child(f.c.tree, n, 2), s)
  end;
  quiet := f.quiet; f.quiet := true; head := s; i := 0;
  (*@ invariant -: head -- состояние в начале итерации, не меньше s; растёт с каждым шагом
      variant: MaxTracked + 1 - i
  *)
  repeat
    t := head; Round(f, n, k, t, out);
    next := s; Join(next, t); stable := Same(next, head); head := next; inc(i)
  until stable or (i > MaxTracked);
  f.quiet := quiet; t := head; Round(f, n, k, t, out); s := out
end Loop;

(*@ purpose: Обойти select n: каждая альтернатива и ветвь else -- отдельная ветвь от
      состояния s; receive заполняет место сообщения.
    pre 20: (f # nil) & (f.c # nil)
    pre 21: Ast.IsNode(f.c.tree, n) & (Ast.Kind(f.c.tree, n) = Ast.NSelectStmt)
    modifies: f.c.diag^, s
    example: | receive(e, m): dispose(m) -- m в конце ветви пуста
*)
procedure Select(f: Flow; n: integer; var s: State);
  var a: integer; t, start: State;
begin
  assert((f # nil) & (f.c # nil), 20);
  assert(Ast.IsNode(f.c.tree, n) & (Ast.Kind(f.c.tree, n) = Ast.NSelectStmt), 21);
  a := Ast.Child(f.c.tree, n, 0); start := s;
  Seq(f, Ast.Child(f.c.tree, n, 1), s);
  (*@ invariant -: s -- объединение ветви else и альтернатив до a
      variant: Ast.Count(f.c.tree) - a
  *)
  while a # Ast.NoNode do
    t := start; Call(f, a, t); Seq(f, Ast.Child(f.c.tree, a, 2), t); Join(s, t);
    a := Ast.Next(f.c.tree, a)
  end
end Select;

(*@ purpose: Оператор n.
    pre 20: (f # nil) & (f.c # nil)
    pre 21: Ast.IsNode(f.c.tree, n)
    modifies: f.c.diag^, s
*)
procedure Stmt(f: Flow; n: integer; var s: State);
  var k, a: integer; t, all: State; own: boolean;
begin
  assert((f # nil) & (f.c # nil), 20);
  assert(Ast.IsNode(f.c.tree, n), 21);
  k := Ast.Kind(f.c.tree, n);
  if k = Ast.NAssign then Assign(f, n, s)
  elsif k = Ast.NCallStmt then Call(f, n, s)
  elsif k = Ast.NIf then
    Expr(f, Ast.Child(f.c.tree, n, 0), s); t := s;
    Seq(f, Ast.Child(f.c.tree, n, 1), s); Seq(f, Ast.Child(f.c.tree, n, 2), t); Join(s, t)
  elsif k = Ast.NCase then
    Expr(f, Ast.Child(f.c.tree, n, 0), s); a := Ast.Child(f.c.tree, n, 1); Clear(all);
    (*@ invariant -: all -- объединение состояний после вариантов до a
        variant: Ast.Count(f.c.tree) - a
    *)
    while a # Ast.NoNode do
      t := s; Seq(f, Ast.Child(f.c.tree, a, 1), t); Join(all, t); a := Ast.Next(f.c.tree, a)
    end;
    if Ast.Child(f.c.tree, n, 2) # Ast.NoNode then
      Seq(f, Ast.Child(f.c.tree, n, 2), s); Join(all, s)
    end;
    s := all
  elsif (k = Ast.NWhile) or (k = Ast.NRepeat) or (k = Ast.NFor) then Loop(f, n, s)
  elsif k = Ast.NSpawn then Call(f, n, s)
  elsif k = Ast.NSelectStmt then Select(f, n, s)
  elsif k = Ast.NReturn then
    a := Ast.Child(f.c.tree, n, 0);
    if (a # Ast.NoNode) & IsLin(f, a) then own := Move(f, a, s) else Expr(f, a, s) end;
    Exit(f, s)
  end
end Stmt;

procedure Seq(f: Flow; n: integer; var s: State);
begin
  assert((f # nil) & (f.c # nil), 20);
  (*@ invariant -: операторы списка до n обойдены
      variant: Ast.Count(f.c.tree) - n
  *)
  while n # Ast.NoNode do Stmt(f, n, s); n := Ast.Next(f.c.tree, n) end
end Seq;

(*@ purpose: Добавить место узла описания d (параметр или переменная) с начальным
      состоянием own, если его тип -- линейный указатель и вид объекта -- kind.
    pre 20: (f # nil) & (f.c # nil)
    modifies: f^, f.c.diag^, s
*)
procedure Track(f: Flow; d, kind: integer; own: boolean; var s: State);
  var o, t: integer;
begin
  assert((f # nil) & (f.c # nil), 20);
  o := Sem.ObjOf(f.c.sem, d); t := Types.NoType;
  if o # Symbols.NoObj then t := short(Symbols.Get(f.c.syms, o, Symbols.FType)) end;
  if (t > Types.NoType) & (t < Types.Count(f.c.types))
      & (Symbols.Get(f.c.syms, o, Symbols.FKind) = kind)
      & TypeRel.IsLinearPtr(f.c.types, t) then
    if f.n < MaxTracked then
      f.objs[f.n] := o; f.decls[f.n] := d; s.own[f.n] := own; inc(f.n)
    else CheckCtx.Fail(f.c, d, "too many linear variables")
    end
  end
end Track;

(*@ purpose: Проверить владение в процедуре n (параметры и локальные описания уже
      объявлены и проверены без ошибок).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NProcDecl)
    modifies: c.diag^
    example: procedure P(l: Line); begin end P -- ошибка: l может владеть в конце
*)
procedure Proc*(c: CheckCtx.Ctx; n: integer);
  var f: Flow; s: State; d: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NProcDecl), 21);
  new(f); f.c := c; f.n := 0; f.quiet := false; Clear(s);
  d := Ast.Child(c.tree, n, 0);
  (*@ invariant -: параметры до d учтены
      variant: Ast.Count(c.tree) - d
  *)
  while d # Ast.NoNode do Track(f, d, Symbols.OParam, true, s); d := Ast.Next(c.tree, d) end;
  d := Ast.Child(c.tree, n, 2);
  (*@ invariant -: локальные описания до d учтены
      variant: Ast.Count(c.tree) - d
  *)
  while d # Ast.NoNode do
    if Ast.Kind(c.tree, d) = Ast.NVarDecl then Track(f, d, Symbols.OVar, false, s) end;
    d := Ast.Next(c.tree, d)
  end;
  Seq(f, Ast.Child(c.tree, n, 3), s);
  Exit(f, s)
end Proc;

(*@ purpose: Проверить операторы тела модуля root (отслеживаемых мест нет: только X-5).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule)
    modifies: c.diag^
    example: тело с if F() # nil then ... -- ошибка: результат F теряется
*)
procedure Body*(c: CheckCtx.Ctx; root: integer);
  var f: Flow; s: State;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule), 21);
  new(f); f.c := c; f.n := 0; f.quiet := false; Clear(s);
  Seq(f, Ast.Child(c.tree, root, 2), s)
end Body;

end CheckLinear.
