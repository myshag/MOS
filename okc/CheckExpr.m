(*@ module: CheckExpr
    kind: lib
    purpose: Проверка выражений, обозначений и вызовов Оберона-К: типы и значения констант в Sem.
    note: Expr проверяет выражение-значение, Operand -- ещё и имя типа или модуля (нужно для
      аргументов встроенных и для основы выбора). Результат -- номер типа, 0 при ошибке (о ней
      уже сообщено). Результаты узлов записываются в c.sem: тип, объект, значение константы.
      Call проверяет вызов (NCall или NCallStmt): результат -- тип значения, NoResult для
      процедуры, 0 при ошибке. Модульные константы целых, знаков, булевых и множеств свёрнуты.
*)
module CheckExpr;

import Ast, CheckAtom, CheckCall, CheckCtx, CheckOpNode, Sem, Types;

const
  NoResult* = CheckCall.NoResult;
  NameBuf = 256;

(*@ purpose: Проверить операнд n: выражение, имя типа или имя модуля; тип 0 при ошибке или у модуля.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: для a + 1 с a типа integer результат Types.TInt
*)
procedure ^ Operand*(c: CheckCtx.Ctx; n: integer): integer;

(*@ purpose: Проверить выражение n как значение (не тип, не модуль,
      не встроенная); тип 0 при ошибке.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: для a + 1 с a типа integer результат Types.TInt
*)
procedure Expr*(c: CheckCtx.Ctx; n: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Operand(c, n);
  if CheckAtom.IsNonValue(c, n) then
    CheckCtx.Fail(c, n, "value expected"); result := Types.NoType
  elsif CheckAtom.IsTypeName(c, n) then
    CheckCtx.Fail(c, n, "type name used as a value"); result := Types.NoType
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Expr;

(*@ purpose: Проверить выбор n: поле записи или член модуля.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NSelect)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: r.x и Out.Ln
*)
procedure Select(c: CheckCtx.Ctx; n: integer): integer;
  var result, base, bt, id: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NSelect), 21);
  result := Types.NoType;
  base := Ast.Child(c.tree, n, 0);
  id := CheckCtx.NameId(c, n);
  bt := Operand(c, base);
  if CheckAtom.IsModuleName(c, base) then
    result := CheckAtom.Member(c, n, Sem.ObjOf(c.sem, base), id)
  elsif bt # Types.NoType then
    if CheckAtom.IsTypeName(c, base) then
      CheckCtx.Fail(c, n, "selector applied to a type")
    else
      result := CheckAtom.Field(c, n, bt, id)
    end
  elsif CheckAtom.IsNonValue(c, base) then CheckCtx.Fail(c, n, "invalid selector")
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Select;

(*@ purpose: Проверить один индекс idx массива типа t: целое выражение, в границах закрытого
      массива; результат -- тип элемента или 0.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, idx) & (t >= 1) & (t < Types.Count(c.types))
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: для a: array 8 of char и индекса 9 ошибка выхода за границы
*)
procedure OneIndex(c: CheckCtx.Ctx; idx, t: integer): integer;
  var result, it: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, idx) & (t >= 1) & (t < Types.Count(c.types)), 21);
  result := Types.NoType;
  it := Expr(c, idx);
  if Types.Kind(c.types, t) # Types.KArray then CheckCtx.Fail(c, idx, "too many indices")
  elsif it = Types.NoType then (* ошибка уже сообщена *)
  elsif ~CheckAtom.IsIntegral(c, it) then CheckCtx.Fail(c, idx, "integer index expected")
  elsif Sem.IsConst(c.sem, idx) & (Types.Len(c.types, t) >= 0)
      & ((Sem.Value(c.sem, idx) < 0) or (Sem.Value(c.sem, idx) >= Types.Len(c.types, t))) then
    CheckCtx.Fail(c, idx, "index out of range")
  else
    result := Types.Base(c.types, t)
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end OneIndex;

(*@ purpose: Проверить индексацию n: основа (массив или указатель на массив) и список индексов.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NIndex)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: a[i, j] -- элемент двумерного массива
*)
procedure Index(c: CheckCtx.Ctx; n: integer): integer;
  var result, bt, idx: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NIndex), 21);
  bt := Expr(c, Ast.Child(c.tree, n, 0));
  result := bt;
  if (bt # Types.NoType) & (Types.Kind(c.types, bt) = Types.KPointer) then
    result := Types.Base(c.types, bt)
  end;
  idx := Ast.Child(c.tree, n, 1);
  (*@ invariant -: result -- тип после применения индексов до idx, 0 после ошибки
      variant: Ast.Count(c.tree) - idx
  *)
  while (idx # Ast.NoNode) & (result # Types.NoType) do
    result := OneIndex(c, idx, result);
    idx := Ast.Next(c.tree, idx)
  end;
  if result # Types.NoType then Sem.SetType(c.sem, n, result) end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Index;

(*@ purpose: Проверить разыменование n: основа -- указатель.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NDeref)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: p^ -- запись, на которую указывает p
*)
procedure Deref(c: CheckCtx.Ctx; n: integer): integer;
  var result, bt: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NDeref), 21);
  result := Types.NoType;
  bt := Expr(c, Ast.Child(c.tree, n, 0));
  if bt # Types.NoType then
    if Types.Kind(c.types, bt) = Types.KPointer then
      result := Types.Base(c.types, bt);
      Sem.SetType(c.sem, n, result)
    else CheckCtx.Fail(c, n, "pointer expected")
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Deref;

(*@ purpose: Проверить унарную операцию n: тип по операнду, значение константы при константном
      операнде.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NUnary)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: -x для x типа integer -- integer
*)
procedure Unary(c: CheckCtx.Ctx; n: integer): integer;
  var result, a, ta: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NUnary), 21);
  result := Types.NoType;
  a := Ast.Child(c.tree, n, 0);
  ta := Expr(c, a);
  if ta # Types.NoType then result := CheckOpNode.Unary(c, n, a, ta) end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Unary;

(*@ purpose: Проверить бинарную операцию n: типы операндов, тип результата, значение константы.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NBinary)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: a + 1 с a типа longint -- longint
*)
procedure Binary(c: CheckCtx.Ctx; n: integer): integer;
  var result, a, b, ta, tb: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NBinary), 21);
  result := Types.NoType;
  a := Ast.Child(c.tree, n, 0); b := Ast.Child(c.tree, n, 1);
  ta := Expr(c, a); tb := Expr(c, b);
  if (ta # Types.NoType) & (tb # Types.NoType) then
    result := CheckOpNode.Binary(c, n, a, b, ta, tb)
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Binary;

(*@ purpose: Проверить элемент el множества: целые границы; при константных границах дописать
      биты в маску mask (ok -- пока всё константно).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, el) & (Ast.Kind(c.tree, el) = Ast.NElement)
    pre 22: (mask >= 0) & (mask <= 4294967295)
    variant: el
    modifies: c.diag^, c.names^, c.types^, c.sem^, mask, ok
    example: 1..3 добавляет биты 1, 2, 3
*)
procedure Element(c: CheckCtx.Ctx; el: integer; var mask: longint; var ok: boolean);
  var lo, hi, t: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, el) & (Ast.Kind(c.tree, el) = Ast.NElement), 21);
  assert((mask >= 0) & (mask <= 4294967295), 22);
  lo := Ast.Child(c.tree, el, 0); hi := Ast.Child(c.tree, el, 1);
  t := Expr(c, lo);
  if (t # Types.NoType) & ~CheckAtom.IsIntegral(c, t) then
    CheckCtx.Fail(c, lo, "integer expected"); ok := false
  end;
  if hi # Ast.NoNode then
    t := Expr(c, hi);
    if (t # Types.NoType) & ~CheckAtom.IsIntegral(c, t) then
      CheckCtx.Fail(c, hi, "integer expected"); ok := false
    end
  else hi := lo
  end;
  if ok & Sem.IsConst(c.sem, lo) & Sem.IsConst(c.sem, hi) then
    if ~CheckOpNode.AddBits(mask, Sem.Value(c.sem, lo), Sem.Value(c.sem, hi)) then
      CheckCtx.Fail(c, el, "set element out of range")
    end
  elsif ok & (Sem.IsConst(c.sem, lo) or Sem.IsConst(c.sem, hi)) then
    ok := false; t := lo;
    if ~Sem.IsConst(c.sem, lo) then t := hi end;
    if (Sem.Value(c.sem, t) < 0) or (Sem.Value(c.sem, t) > 31) then
      CheckCtx.Fail(c, el, "set element out of range")
    end
  else ok := false
  end
end Element;

(*@ purpose: Проверить множество n: тип set; константа, если все элементы константны.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NSet)
    variant: n
    post 60: result = Types.TSet
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: {1, 3..5} -- константа 58
*)
procedure SetExpr(c: CheckCtx.Ctx; n: integer): integer;
  var result, el: integer; mask: longint; ok: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NSet), 21);
  mask := 0; ok := true;
  el := Ast.Child(c.tree, n, 0);
  (*@ invariant -: проверены элементы до el; mask -- биты константных элементов
      variant: Ast.Count(c.tree) - el
  *)
  while el # Ast.NoNode do
    Element(c, el, mask, ok);
    el := Ast.Next(c.tree, el)
  end;
  result := Types.TSet;
  Sem.SetType(c.sem, n, result);
  if ok then Sem.SetConst(c.sem, n, mask) end;
  assert(result = Types.TSet, 60);
  return result
end SetExpr;

(*@ purpose: Проверить каждый аргумент вызова n как операнд (builtin) или значение (иначе).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    variant: n
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: аргументы f(a, b + 1) получают типы
*)
procedure CheckArgs(c: CheckCtx.Ctx; n: integer; operands: boolean);
  var arg, t: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  arg := Ast.Child(c.tree, n, 1);
  (*@ invariant -: проверены аргументы до arg
      variant: Ast.Count(c.tree) - arg
  *)
  while arg # Ast.NoNode do
    if operands then t := Operand(c, arg) else t := Expr(c, arg) end;
    arg := Ast.Next(c.tree, arg)
  end
end CheckArgs;

(*@ purpose: Проверить вызов n (NCall или NCallStmt; так же -- голову spawn и альтернативы
      select): тип значения, NoResult для процедуры, 0 при ошибке.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (Ast.Kind(c.tree, n) = Ast.NCall) or (Ast.Kind(c.tree, n) = Ast.NCallStmt)
      or (Ast.Kind(c.tree, n) = Ast.NSpawn) or (Ast.Kind(c.tree, n) = Ast.NAlt)
    variant: n
    post 60: (result >= NoResult) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: Call для inc(i) даёт NoResult, для len(a) -- integer
*)
procedure Call*(c: CheckCtx.Ctx; n: integer): integer;
  var result, callee, ct: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((Ast.Kind(c.tree, n) = Ast.NCall) or (Ast.Kind(c.tree, n) = Ast.NCallStmt)
    or (Ast.Kind(c.tree, n) = Ast.NSpawn) or (Ast.Kind(c.tree, n) = Ast.NAlt), 22);
  callee := Ast.Child(c.tree, n, 0);
  ct := Operand(c, callee);
  CheckArgs(c, n, CheckAtom.IsNonValue(c, callee));
  result := CheckCall.Finish(c, n, ct);
  assert((result >= NoResult) & (result < Types.Count(c.types)), 60);
  return result
end Call;

procedure Operand*(c: CheckCtx.Ctx; n: integer): integer;
  var result, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  k := Ast.Kind(c.tree, n);
  if (k >= Ast.NIntLit) & (k <= Ast.NNil) then result := CheckAtom.Literal(c, n)
  elsif k = Ast.NIdent then result := CheckAtom.Ident(c, n)
  elsif k = Ast.NSelect then result := Select(c, n)
  elsif k = Ast.NIndex then result := Index(c, n)
  elsif k = Ast.NDeref then result := Deref(c, n)
  elsif k = Ast.NUnary then result := Unary(c, n)
  elsif k = Ast.NBinary then result := Binary(c, n)
  elsif k = Ast.NSet then result := SetExpr(c, n)
  elsif k = Ast.NCall then
    result := Call(c, n);
    if result = NoResult then
      CheckCtx.Fail(c, n, "procedure has no value"); result := Types.NoType
    end
  else
    CheckCtx.Fail(c, n, "expression expected"); result := Types.NoType
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Operand;

end CheckExpr.
