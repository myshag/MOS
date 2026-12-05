(*@ module: CheckOpNode
    kind: lib
    purpose: Типы и свёртка констант для унарных и бинарных операций по уже проверенным операндам.
    note: Операнды проверены вызывающим (CheckExpr); результат -- номер типа, 0 при ошибке (о ней
      уже сообщено). Значение константы записывается в Sem узла операции.
*)
module CheckOpNode;

import Ast, CheckCtx, CheckOps, Scan, Sem, Types;

(*@ purpose: Свернуть константную бинарную операцию n над узлами a и b типов ta и rt (результат);
      при невозможности свёртки (деление на ноль, переполнение) сообщить об ошибке.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & Ast.IsNode(c.tree, a) & Ast.IsNode(c.tree, b)
    pre 22: Sem.IsConst(c.sem, a) & Sem.IsConst(c.sem, b)
    pre 23: (ta >= 1) & (ta < Types.Count(c.types)) & (rt >= 1) & (rt < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: 7 div 0 -- ошибка деления на ноль
*)
procedure FoldBinary(c: CheckCtx.Ctx; n, a, b, ta, rt: integer);
  var v: longint; op: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & Ast.IsNode(c.tree, a) & Ast.IsNode(c.tree, b), 21);
  assert(Sem.IsConst(c.sem, a) & Sem.IsConst(c.sem, b), 22);
  assert((ta >= 1) & (ta < Types.Count(c.types)) & (rt >= 1) & (rt < Types.Count(c.types)), 23);
  op := short(Ast.Val(c.tree, n));
  if op = Scan.Slash then
    if Types.Kind(c.types, ta) = Types.TSet then
      if CheckOps.Fold(op, true, Sem.Value(c.sem, a), Sem.Value(c.sem, b), v) then
        Sem.SetConst(c.sem, n, v)
      end
    end
  elsif ~CheckOps.Fold(op, Types.Kind(c.types, ta) = Types.TSet, Sem.Value(c.sem, a),
      Sem.Value(c.sem, b), v) then
    if ((op = Scan.KwDiv) or (op = Scan.KwMod)) & (Sem.Value(c.sem, b) = 0) then
      CheckCtx.Fail(c, n, "division by zero")
    else
      CheckCtx.Fail(c, n, "constant expression is not computable")
    end
  elsif CheckOps.Fits(c.types, rt, v) then Sem.SetConst(c.sem, n, v)
  else CheckCtx.Fail(c, n, "constant overflow")
  end
end FoldBinary;

(*@ purpose: Добавить в маску mask биты lo..hi; ложь, если границы вне 0..31.
    pre 20: (mask >= 0) & (mask <= 4294967295)
    modifies: mask
    example: AddBits(m, 1, 3) добавляет биты 1, 2, 3
*)
procedure AddBits*(var mask: longint; lo, hi: longint): boolean;
  var result: boolean; i, p, m: longint;
begin
  assert((mask >= 0) & (mask <= 4294967295), 20);
  result := (lo >= 0) & (lo <= 31) & (hi >= 0) & (hi <= 31);
  p := 1; i := 0; m := 0;
  (*@ invariant -: p = 2^i
      variant: 32 - i
  *)
  while result & (i <= hi) do
    if (i >= lo) & CheckOps.Fold(Scan.Plus, true, mask, p, m) then mask := m end;
    p := p * 2; inc(i)
  end;
  return result
end AddBits;

(*@ purpose: Тип унарной операции n над операндом a типа ta (ta # 0), свёртка константы;
      минус от целого литерала, дающий значение типа integer, имеет тип integer.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & Ast.IsNode(c.tree, a)
    pre 22: (ta >= 1) & (ta < Types.Count(c.types))
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: -x для x типа integer -- integer
*)
procedure Unary*(c: CheckCtx.Ctx; n, a, ta: integer): integer;
  var result, op: integer; v: longint;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & Ast.IsNode(c.tree, a), 21);
  assert((ta >= 1) & (ta < Types.Count(c.types)), 22);
  op := short(Ast.Val(c.tree, n)); v := 0;
  result := CheckOps.UnaryType(c.types, op, ta);
  if result = Types.NoType then CheckCtx.Fail(c, n, "operand of wrong type")
  elsif Sem.IsConst(c.sem, a) then
    if ~CheckOps.FoldUnary(op, Types.Kind(c.types, ta) = Types.TSet, Sem.Value(c.sem, a), v) then
      CheckCtx.Fail(c, n, "constant overflow"); result := Types.NoType
    else
      if (result = Types.TLong) & (Ast.Kind(c.tree, a) = Ast.NIntLit)
          & CheckOps.Fits(c.types, Types.TInt, v) then
        result := Types.TInt (* -2147483648 -- integer *)
      end;
      if CheckOps.Fits(c.types, result, v) then
        Sem.SetType(c.sem, n, result); Sem.SetConst(c.sem, n, v)
      else
        CheckCtx.Fail(c, n, "constant overflow"); result := Types.NoType
      end
    end
  else Sem.SetType(c.sem, n, result)
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Unary;

(*@ purpose: Тип бинарной операции n над операндами a, b типов ta, tb (оба # 0), свёртка константы.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & Ast.IsNode(c.tree, a) & Ast.IsNode(c.tree, b)
    pre 22: (ta >= 1) & (ta < Types.Count(c.types)) & (tb >= 1) & (tb < Types.Count(c.types))
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: a + 1 с a типа longint -- longint
*)
procedure Binary*(c: CheckCtx.Ctx; n, a, b, ta, tb: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & Ast.IsNode(c.tree, a) & Ast.IsNode(c.tree, b), 21);
  assert((ta >= 1) & (ta < Types.Count(c.types)) & (tb >= 1) & (tb < Types.Count(c.types)), 22);
  result := CheckOps.BinaryType(c.types, short(Ast.Val(c.tree, n)), ta, tb);
  if result = Types.NoType then CheckCtx.Fail(c, n, "operands of wrong type")
  else
    Sem.SetType(c.sem, n, result);
    if Sem.IsConst(c.sem, a) & Sem.IsConst(c.sem, b) then FoldBinary(c, n, a, b, ta, result) end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Binary;

end CheckOpNode.
