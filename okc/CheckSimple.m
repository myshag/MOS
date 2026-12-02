(*@ module: CheckSimple
    kind: lib
    purpose: Проверка простых операторов и условий: присваивание, вызов процедуры, return,
      логическое условие.
    note: Ошибки сообщаются в c.diag; выражение с типом 0 уже ошибочно, о нём не сообщается
      повторно. Тип результата проверяемой процедуры берётся из объекта c.proc.
*)
module CheckSimple;

import Ast, CheckAccess, CheckCtx, CheckExpr, Symbols, TypeRel, Types;

(*@ purpose: Проверить условие n: выражение типа boolean.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: условие i < 10 проходит, условие i -- ошибка
*)
procedure Cond*(c: CheckCtx.Ctx; n: integer);
  var t: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  t := CheckExpr.Expr(c, n);
  if (t # Types.NoType) & (Types.Kind(c.types, t) # Types.TBool) then
    CheckCtx.Fail(c, n, "boolean expression expected")
  end
end Cond;

(*@ purpose: Проверить присваивание n: слева переменная (не открытый массив), справа значение
      совместимого типа.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NAssign)
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: i := 1 проходит, 1 := i -- ошибка
*)
procedure Assign*(c: CheckCtx.Ctx; n: integer);
  var lhs, rhs, lt, rt: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NAssign), 21);
  lhs := Ast.Child(c.tree, n, 0); rhs := Ast.Child(c.tree, n, 1);
  lt := CheckExpr.Expr(c, lhs);
  rt := CheckExpr.Expr(c, rhs);
  if lt = Types.NoType then (* ошибка уже сообщена *)
  elsif ~CheckAccess.IsVariable(c, lhs) then CheckCtx.Fail(c, lhs, "variable expected")
  elsif (Types.Kind(c.types, lt) = Types.KArray) & (Types.Len(c.types, lt) = Types.Open) then
    CheckCtx.Fail(c, lhs, "cannot assign to an open array")
  elsif (rt # Types.NoType) & ~TypeRel.Assignable(c.types, lt, rt) then
    CheckCtx.Fail(c, rhs, "incompatible assignment")
  end
end Assign;

(*@ purpose: Проверить вызов процедуры n как оператор: функция в роли оператора -- ошибка.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NCallStmt)
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: inc(i) проходит, len(a) -- ошибка
*)
procedure CallStmt*(c: CheckCtx.Ctx; n: integer);
  var t: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NCallStmt), 21);
  t := CheckExpr.Call(c, n);
  if t > Types.NoType then CheckCtx.Fail(c, n, "function result is not used") end
end CallStmt;

(*@ purpose: Тип результата проверяемой процедуры c.proc; 0 вне процедуры и у собственно
      процедуры.
    pre 20: c # nil
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: -
    example: для function F(): integer результат Types.TInt
*)
procedure ResultType(c: CheckCtx.Ctx): integer;
  var result, sig: integer;
begin
  assert(c # nil, 20);
  result := Types.NoType;
  if c.proc # Symbols.NoObj then
    sig := short(Symbols.Get(c.syms, c.proc, Symbols.FType));
    if (sig > Types.NoType) & (sig < Types.Count(c.types)) then
      if Types.Kind(c.types, sig) = Types.KProc then result := Types.Base(c.types, sig) end
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end ResultType;

(*@ purpose: Проверить return n: есть только в функции, значение совместимо с типом результата.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NReturn)
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: return 0 в функции типа integer проходит, в собственно процедуре -- ошибка
*)
procedure Return*(c: CheckCtx.Ctx; n: integer);
  var e, rt, t: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NReturn), 21);
  e := Ast.Child(c.tree, n, 0);
  rt := ResultType(c);
  t := Types.NoType;
  if e # Ast.NoNode then t := CheckExpr.Expr(c, e) end;
  if rt = Types.NoType then CheckCtx.Fail(c, n, "return outside a function")
  elsif e = Ast.NoNode then CheckCtx.Fail(c, n, "return value expected")
  elsif (t # Types.NoType) & ~TypeRel.Assignable(c.types, rt, t) then
    CheckCtx.Fail(c, e, "incompatible return value")
  end
end Return;

end CheckSimple.
