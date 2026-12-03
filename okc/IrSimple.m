(*@ module: IrSimple
    kind: lib
    purpose: Простые операторы в IR: присваивание, вызов, return, spawn, select; выход из
      процедуры и условия.
    note: Операторы ветвей select генерирует процедура body (IrStmt.Seq), чтобы модуль не
      зависел от IrStmt.
*)
module IrSimple;

import Ast, IrCtx, IrExpr, IrLinear, IrLoc, IrNode, IrTask;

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
      массивы (IrLinear.Leave), снять кадр теневого стека, затем ret void; дальше -- новый
      блок.
    pre 20: (g # nil) & (g.c # nil)
    modifies: g^, g.out^, g.entry^
    example: конец тела процедуры P
*)
procedure Exit*(g: IrCtx.Gen);
begin
  assert((g # nil) & (g.c # nil), 20);
  IrLinear.Leave(g); IrCtx.Pop(g);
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
    IrLinear.Leave(g); IrCtx.Pop(g);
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
procedure Cond*(g: IrCtx.Gen; e: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, e), 21);
  result := IrExpr.Scalar(g, e, IrNode.TBool);
  assert((result >= 1) & (result <= g.temps), 60);
  return result
end Cond;

(*@ purpose: Сгенерировать оператор s, если он простой (присваивание, вызов, return, spawn,
      select); операторы ветвей select -- процедурой body. Результат -- оператор обработан.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, s)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: Stmt(g, узел x := 1, IrStmt.Seq) = true; для if -- false
*)
procedure Stmt*(g: IrCtx.Gen; s: integer; body: IrTask.Body): boolean;
  var result: boolean; k, v: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, s), 21);
  k := Ast.Kind(g.c.tree, s); result := true;
  if k = Ast.NAssign then Assign(g, s)
  elsif k = Ast.NCallStmt then v := IrExpr.Call(g, s)
  elsif k = Ast.NReturn then Return(g, s)
  elsif k = Ast.NSpawn then IrTask.Spawn(g, s)
  elsif k = Ast.NSelectStmt then IrTask.Select(g, s, body)
  else result := false
  end;
  return result
end Stmt;

end IrSimple.
