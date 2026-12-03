(*@ module: IrStmt
    kind: lib
    purpose: Операторы в IR: присваивание, вызов, if, while, repeat, for, case, return.
    note: Обход спускается только в узлы с номером меньше узла-владельца списка (дерево
      строится снизу вверх), поэтому номер владельца n -- вариант рекурсии. Аннотации в
      списках пропускаются. Ветви case: широкие диапазоны меток -- сравнениями, остальные
      метки -- командой switch (ветвь else в case обязательна).
*)
module IrStmt;

import Ast, IrCtx, IrExpr, IrLinear, IrLoc, IrNode, IrOps;

const
  MaxSpread = 64;   (* диапазон меток case шире этого проверяется сравнениями *)

(*@ purpose: Присваивание n: скаляр -- с приведением типа, массив, запись и строка --
      копированием (в открытый массив -- с проверкой размера), линейный указатель --
      переносом (источник становится nil, проверяемое место-приёмник должно быть пусто).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NAssign)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: x := i + 1; s := "abc"
*)
procedure Assign(g: IrCtx.Gen; n: integer);
  var rhs, count, room, ok, v: integer; l, r: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NAssign), 21);
  rhs := Ast.Child(g.c.tree, n, 1);
  if IrNode.IsLinear(g, IrCtx.TypeOf(g, Ast.Child(g.c.tree, n, 0))) then
    v := IrExpr.Take(g, rhs);   (* источник пуст до вычисления места: p.next := p -- ловушка *)
    IrExpr.Loc(g, Ast.Child(g.c.tree, n, 0), l);
    IrLinear.Put(g, l, v, ~IrLinear.Tracked(g, Ast.Child(g.c.tree, n, 0)), IrCtx.Line(g, n))
  else IrExpr.Loc(g, Ast.Child(g.c.tree, n, 0), l)
  end;
  if IrNode.IsLinear(g, l.ty) then (* записано *)
  elsif IrNode.IsScalar(g, l.ty) then IrLoc.Store(g, l, IrExpr.Scalar(g, rhs, l.ty))
  else
    IrExpr.Loc(g, rhs, r);
    if IrNode.IsString(g, r.ty) then count := IrLoc.Len(g, r, 0)
    else count := IrLoc.Bytes(g, r)
    end;
    if l.dims > 0 then
      room := IrLoc.Bytes(g, l); ok := IrCtx.Temp(g);
      IrCtx.Def(g, ok); IrCtx.S(g, "icmp ule i64 "); IrCtx.T(g, count); IrCtx.S(g, ", ");
      IrCtx.T(g, room); IrCtx.Ln(g);
      IrCtx.Check(g, ok, IrCtx.TrapIndex, IrCtx.Line(g, n))
    end;
    IrLoc.Copy(g, l.addr, r.addr, count)
  end
end Assign;

(*@ purpose: Выйти из процедуры без результата: проверить локальные линейные записи и
      массивы (IrLinear.Leave), затем ret void; дальше -- новый блок.
    pre 20: (g # nil) & (g.c # nil)
    modifies: g^, g.out^, g.entry^
    example: конец тела процедуры P
*)
procedure Exit*(g: IrCtx.Gen);
begin
  assert((g # nil) & (g.c # nil), 20);
  IrLinear.Leave(g);
  IrCtx.Ins(g, "ret void"); IrCtx.Ln(g); IrCtx.Term(g)
end Exit;

(*@ purpose: return n: возврат значения (приведённого к типу результата) или из процедуры.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NReturn)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: return result -- ret i32 %t.k
*)
procedure Return(g: IrCtx.Gen; n: integer);
  var e, v: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NReturn), 21);
  e := Ast.Child(g.c.tree, n, 0);
  if (e # Ast.NoNode) & (g.resType # 0) then
    if IrNode.IsLinear(g, g.resType) then v := IrExpr.Take(g, e)
    else v := IrExpr.Scalar(g, e, g.resType)
    end;
    IrLinear.Leave(g);
    IrCtx.Ins(g, "ret "); IrCtx.V(g, g.resType); IrCtx.S(g, " "); IrCtx.T(g, v);
    IrCtx.Ln(g); IrCtx.Term(g)
  else Exit(g)
  end
end Return;

(*@ purpose: Временное i1 -- значение условия e.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, e)
    post 60: (result >= 1) & (result <= g.temps)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: Cond(g, узел i < n)
*)
procedure Cond(g: IrCtx.Gen; e: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, e), 21);
  result := IrExpr.Scalar(g, e, IrNode.TBool);
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end Cond;

(*@ purpose: Список операторов first узла-владельца n; узлы с номером не меньше n
      пропускаются.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    variant: n
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: Seq(g, узел процедуры, первый оператор тела)
*)
procedure ^ Seq*(g: IrCtx.Gen; n, first: integer);

(*@ purpose: Цикл for n: переменная от начала до конца (конец вычисляется один раз) с
      постоянным шагом.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NFor)
    variant: n
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: for i := 0 to n - 1 do ... end
*)
procedure For(g: IrCtx.Gen; n: integer);
  var hi, cur, ok, head, body, out, op: integer; step: longint; v: IrLoc.Loc;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NFor), 21);
  IrLoc.Var(g, IrCtx.ObjOf(g, n), v);
  IrLoc.Store(g, v, IrExpr.Scalar(g, Ast.Child(g.c.tree, n, 0), v.ty));
  hi := IrExpr.Scalar(g, Ast.Child(g.c.tree, n, 1), v.ty);
  step := 1;
  if Ast.Child(g.c.tree, n, 2) # Ast.NoNode then step := IrCtx.Value(g, Ast.Child(g.c.tree, n, 2))
  end;
  op := IrOps.OpLeq;
  if step < 0 then op := IrOps.OpGeq end;
  head := IrCtx.Label(g); body := IrCtx.Label(g); out := IrCtx.Label(g);
  IrCtx.Place(g, head);
  cur := IrLoc.Load(g, v);
  ok := IrOps.Compare(g, op, cur, hi, v.ty);
  IrCtx.CondBr(g, ok, body, out);
  IrCtx.Place(g, body);
  Seq(g, n, Ast.Child(g.c.tree, n, 3));
  cur := IrLoc.Load(g, v);
  IrLoc.Store(g, v, IrOps.Arith(g, IrOps.OpPlus, cur, IrCtx.Const(g, v.ty, step), v.ty, 0));
  IrCtx.Br(g, head);
  IrCtx.Place(g, out)
end For;

(*@ purpose: Проверить широкие диапазоны меток case n сравнениями значения x типа t: при
      попадании -- переход на метку варианта (метки вариантов -- base, base + 1, ...).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (x >= 1) & (t >= 1) & (base >= 1)
    modifies: g^, g.out^
    example: для 0..1000: ... -- два сравнения и условный переход
*)
procedure Wide(g: IrCtx.Gen; n, x, t, base: integer);
  var arm, r, k, lo, hi, a, b, both, next: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (x >= 1) & (t >= 1) & (base >= 1), 21);
  arm := Ast.Child(g.c.tree, n, 1); k := 0;
  (*@ invariant -: k -- число вариантов до arm
      variant: n - arm
  *)
  while (arm # Ast.NoNode) & (arm < n) do
    r := Ast.Child(g.c.tree, arm, 0);
    (*@ invariant -: широкие диапазоны до r проверены
        variant: n - r
    *)
    while (Ast.Kind(g.c.tree, arm) = Ast.NArm) & (r # Ast.NoNode) & (r < n) do
      lo := Ast.Child(g.c.tree, r, 0); hi := Ast.Child(g.c.tree, r, 1);
      if (hi # Ast.NoNode) & (IrCtx.Value(g, hi) - IrCtx.Value(g, lo) >= MaxSpread) then
        a := IrOps.Compare(g, IrOps.OpGeq, x, IrCtx.Const(g, t, IrCtx.Value(g, lo)), t);
        b := IrOps.Compare(g, IrOps.OpLeq, x, IrCtx.Const(g, t, IrCtx.Value(g, hi)), t);
        both := IrCtx.Temp(g); next := IrCtx.Label(g);
        IrCtx.Def(g, both); IrCtx.S(g, "and i1 "); IrCtx.T(g, a); IrCtx.S(g, ", "); IrCtx.T(g, b);
        IrCtx.Ln(g); IrCtx.CondBr(g, both, base + k, next); IrCtx.Place(g, next)
      end;
      r := Ast.Next(g.c.tree, r)
    end;
    if Ast.Kind(g.c.tree, arm) = Ast.NArm then inc(k) end;
    arm := Ast.Next(g.c.tree, arm)
  end
end Wide;

(*@ purpose: Команда switch для узких диапазонов меток case n по значению x типа t (метки
      вариантов -- base, base + 1, ...; прочие значения -- на метку other).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (x >= 1) & (t >= 1) & (base >= 1) & (other >= 1)
    modifies: g^, g.out^
    example: switch i32 %t.5, label %L.9 [ i32 1, label %L.7 ... ]
*)
procedure Switch(g: IrCtx.Gen; n, x, t, base, other: integer);
  var arm, r, k, hi: integer; v, last: longint;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (x >= 1) & (t >= 1) & (base >= 1) & (other >= 1), 21);
  IrCtx.Ins(g, "switch "); IrCtx.V(g, t); IrCtx.S(g, " "); IrCtx.T(g, x);
  IrCtx.S(g, ", label %L."); IrCtx.I(g, other); IrCtx.S(g, " [");
  arm := Ast.Child(g.c.tree, n, 1); k := 0;
  (*@ invariant -: k -- число вариантов до arm
      variant: n - arm
  *)
  while (arm # Ast.NoNode) & (arm < n) do
    r := Ast.Child(g.c.tree, arm, 0);
    (*@ invariant -: узкие диапазоны до r выписаны
        variant: n - r
    *)
    while (Ast.Kind(g.c.tree, arm) = Ast.NArm) & (r # Ast.NoNode) & (r < n) do
      v := IrCtx.Value(g, Ast.Child(g.c.tree, r, 0)); last := v; hi := Ast.Child(g.c.tree, r, 1);
      if hi # Ast.NoNode then last := IrCtx.Value(g, hi) end;
      (*@ invariant -: значения меток до v выписаны
          variant: last - v + 1
      *)
      while (last - v < MaxSpread) & (v <= last) do
        IrCtx.Ln(g); IrCtx.Ins(g, "  "); IrCtx.V(g, t); IrCtx.S(g, " "); IrCtx.I(g, v);
        IrCtx.S(g, ", label %L."); IrCtx.I(g, base + k); inc(v)
      end;
      r := Ast.Next(g.c.tree, r)
    end;
    if Ast.Kind(g.c.tree, arm) = Ast.NArm then inc(k) end;
    arm := Ast.Next(g.c.tree, arm)
  end;
  IrCtx.Ln(g); IrCtx.Ins(g, "]"); IrCtx.Ln(g); IrCtx.Term(g)
end Switch;

(*@ purpose: Оператор case n.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NCase)
    variant: n
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: case ch of "a".."z": ... | "0".."9": ... else ... end
*)
procedure Case(g: IrCtx.Gen; n: integer);
  var e, t, x, arm, base, k, other, done: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NCase), 21);
  e := Ast.Child(g.c.tree, n, 0); t := IrCtx.TypeOf(g, e);
  if IrNode.IsString(g, t) then t := IrNode.TChar end;
  x := IrExpr.Scalar(g, e, t);
  base := g.labels + 1; k := 0; arm := Ast.Child(g.c.tree, n, 1);
  (*@ invariant -: для k вариантов до arm выданы метки base..base+k-1
      variant: n - arm
  *)
  while (arm # Ast.NoNode) & (arm < n) do
    if Ast.Kind(g.c.tree, arm) = Ast.NArm then k := IrCtx.Label(g) - base + 1 end;
    arm := Ast.Next(g.c.tree, arm)
  end;
  other := IrCtx.Label(g); done := IrCtx.Label(g);
  Wide(g, n, x, t, base);
  Switch(g, n, x, t, base, other);
  arm := Ast.Child(g.c.tree, n, 1); k := 0;
  (*@ invariant -: варианты до arm (k штук) сгенерированы
      variant: n - arm
  *)
  while (arm # Ast.NoNode) & (arm < n) do
    if Ast.Kind(g.c.tree, arm) = Ast.NArm then
      IrCtx.Place(g, base + k); Seq(g, n, Ast.Child(g.c.tree, arm, 1)); IrCtx.Br(g, done);
      inc(k)
    end;
    arm := Ast.Next(g.c.tree, arm)
  end;
  IrCtx.Place(g, other); Seq(g, n, Ast.Child(g.c.tree, n, 2));
  IrCtx.Place(g, done)
end Case;

(*@ purpose: Оператор if n (elsif -- вложенный if в ветви else).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NIf)
    variant: n
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: if x > 0 then y := 1 else y := 2 end
*)
procedure If(g: IrCtx.Gen; n: integer);
  var yes, no, done: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NIf), 21);
  yes := IrCtx.Label(g); no := IrCtx.Label(g); done := IrCtx.Label(g);
  IrCtx.CondBr(g, Cond(g, Ast.Child(g.c.tree, n, 0)), yes, no);
  IrCtx.Place(g, yes); Seq(g, n, Ast.Child(g.c.tree, n, 1)); IrCtx.Br(g, done);
  IrCtx.Place(g, no); Seq(g, n, Ast.Child(g.c.tree, n, 2));
  IrCtx.Place(g, done)
end If;

(*@ purpose: Цикл while (isWhile) или repeat n.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    pre 22: (Ast.Kind(g.c.tree, n) = Ast.NWhile) or (Ast.Kind(g.c.tree, n) = Ast.NRepeat)
    variant: n
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: while i < n do inc(i) end
*)
procedure Loop(g: IrCtx.Gen; n: integer);
  var head, body, out: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  assert((Ast.Kind(g.c.tree, n) = Ast.NWhile) or (Ast.Kind(g.c.tree, n) = Ast.NRepeat), 22);
  head := IrCtx.Label(g); body := IrCtx.Label(g); out := IrCtx.Label(g);
  IrCtx.Place(g, head);
  if Ast.Kind(g.c.tree, n) = Ast.NWhile then
    IrCtx.CondBr(g, Cond(g, Ast.Child(g.c.tree, n, 0)), body, out);
    IrCtx.Place(g, body); Seq(g, n, Ast.Child(g.c.tree, n, 1)); IrCtx.Br(g, head)
  else
    Seq(g, n, Ast.Child(g.c.tree, n, 0));
    IrCtx.CondBr(g, Cond(g, Ast.Child(g.c.tree, n, 1)), out, head)
  end;
  IrCtx.Place(g, out)
end Loop;

procedure Seq*(g: IrCtx.Gen; n, first: integer);
  var s, k, v: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  s := first;
  (*@ invariant -: операторы списка до s сгенерированы
      variant: n - s
  *)
  while (s # Ast.NoNode) & (s < n) do
    k := Ast.Kind(g.c.tree, s);
    if k = Ast.NAssign then Assign(g, s)
    elsif k = Ast.NCallStmt then v := IrExpr.Call(g, s)
    elsif k = Ast.NReturn then Return(g, s)
    elsif k = Ast.NIf then If(g, s)
    elsif (k = Ast.NWhile) or (k = Ast.NRepeat) then Loop(g, s)
    elsif k = Ast.NFor then For(g, s)
    elsif k = Ast.NCase then Case(g, s)
    end;
    s := Ast.Next(g.c.tree, s)
  end
end Seq;

end IrStmt.
