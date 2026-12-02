(*@ module: CheckFor
    kind: lib
    purpose: Проверка заголовка цикла for: управляющая переменная, границы и шаг.
    note: Тело цикла проверяет CheckStmt. Переменная -- целая переменная или параметр; границы
      присваиваемы ей; шаг -- ненулевая целая константа, помещающаяся в её тип.
*)
module CheckFor;

import Ast, CheckArg, CheckAtom, CheckCtx, CheckExpr, TypeRel, Types;

(*@ purpose: Проверить границу e цикла с переменной типа vt (0 -- тип неизвестен).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, e)
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: граница 10 для переменной integer проходит, граница 1.5 -- ошибка
*)
procedure Limit(c: CheckCtx.Ctx; e, vt: integer);
  var t: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, e), 21);
  t := CheckExpr.Expr(c, e);
  if (t # Types.NoType) & (vt # Types.NoType) & ~TypeRel.Assignable(c.types, vt, t) then
    CheckCtx.Fail(c, e, "for limit of wrong type")
  end
end Limit;

(*@ purpose: Проверить шаг e цикла с переменной типа vt (0 -- тип неизвестен).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, e)
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: by 2 проходит, by 0 и by i -- ошибки
*)
procedure Step(c: CheckCtx.Ctx; e, vt: integer);
  var t: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, e), 21);
  t := CheckExpr.Expr(c, e);
  if t = Types.NoType then (* ошибка уже сообщена *)
  elsif ~TypeRel.IsInteger(c.types, t) or ~CheckArg.IsConst(c, e) then
    CheckCtx.Fail(c, e, "integer constant expected")
  elsif CheckArg.Value(c, e) = 0 then CheckCtx.Fail(c, e, "zero step")
  elsif (vt # Types.NoType) & ~CheckArg.Fits(c, vt, CheckArg.Value(c, e)) then
    CheckCtx.Fail(c, e, "constant out of range")
  end
end Step;

(*@ purpose: Проверить заголовок цикла for n: переменную, начало, конец и шаг.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NFor)
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: for i := 0 to len(a) - 1 do ... end проходит
*)
procedure Head*(c: CheckCtx.Ctx; n: integer);
  var vt: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NFor), 21);
  vt := CheckAtom.ForVar(c, n);
  Limit(c, Ast.Child(c.tree, n, 0), vt);
  Limit(c, Ast.Child(c.tree, n, 1), vt);
  if Ast.Child(c.tree, n, 2) # Ast.NoNode then Step(c, Ast.Child(c.tree, n, 2), vt) end
end Head;

end CheckFor.
