(*@ module: CheckArg
    kind: lib
    purpose: Общие помощники проверки аргументов встроенных: число, тип, вид.
    note: Типы аргументов берёт из Sem, поэтому аргументы вызова проверены до вызова; результат --
      тип (>= 1) или 0 при ошибке (о ней уже сообщено), логический для процедур.
*)
module CheckArg;

import Ast, CheckCtx, CheckOps, Sem, Symbols, TypeRel, Types;

(*@ purpose: Число аргументов вызова n.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: result >= 0
    modifies: -
    example: для f(a, b) результат 2
*)
procedure ArgCount*(c: CheckCtx.Ctx; n: integer): integer;
  var result, a: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := 0; a := Ast.Child(c.tree, n, 1);
  (*@ invariant -: result -- число аргументов до a
      variant: Ast.Count(c.tree) - a
  *)
  while a # Ast.NoNode do inc(result); a := Ast.Next(c.tree, a) end;
  assert(result >= 0, 60);
  return result
end ArgCount;

(*@ purpose: Аргумент номер i (с нуля) вызова n; он существует.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (i >= 0) & (i < ArgCount(c, n))
    post 60: Ast.IsNode(c.tree, result)
    modifies: -
    example: для f(a, b) Arg(c, n, 1) -- узел b
*)
procedure Arg*(c: CheckCtx.Ctx; n, i: integer): integer;
  var result, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((i >= 0) & (i < ArgCount(c, n)), 22);
  result := Ast.Child(c.tree, n, 1); k := 0;
  (*@ invariant -: result -- аргумент номер k
      variant: i - k
  *)
  while k < i do result := Ast.Next(c.tree, result); inc(k) end;
  assert(Ast.IsNode(c.tree, result), 60);
  return result
end Arg;

(*@ purpose: Проверить число аргументов вызова n: от low до high; иначе сообщить об ошибке.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: low <= high
    modifies: c.diag^
    example: для f(a) и low = 2 результат false с ошибкой
*)
procedure Arity*(c: CheckCtx.Ctx; n, low, high: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert(low <= high, 22);
  result := (ArgCount(c, n) >= low) & (ArgCount(c, n) <= high);
  if ~result then CheckCtx.Fail(c, n, "wrong number of arguments") end;
  return result
end Arity;

(*@ purpose: Тип значения-аргумента a; 0, если он ошибочный (о ней уже сообщено) или называет
      тип, модуль или встроенную (тогда сообщается ошибка).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, a)
    post 60: result >= 0
    modifies: c.diag^
    example: для переменной типа integer результат Types.TInt
*)
procedure TypeAt*(c: CheckCtx.Ctx; a: integer): integer;
  var result, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a), 21);
  result := Sem.TypeOf(c.sem, a);
  k := Symbols.NoObj;
  if Sem.ObjOf(c.sem, a) # Symbols.NoObj then
    k := short(Symbols.Get(c.syms, Sem.ObjOf(c.sem, a), Symbols.FKind))
  end;
  if k = Symbols.OType then
    CheckCtx.Fail(c, a, "type name used as a value"); result := Types.NoType
  elsif (k = Symbols.OModule) or (k = Symbols.OBuiltin) then
    CheckCtx.Fail(c, a, "value expected"); result := Types.NoType
  end;
  assert(result >= 0, 60);
  return result
end TypeAt;

(*@ purpose: Аргумент a -- значение числового типа; иначе ошибка. Результат -- тип или 0.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, a)
    post 60: result >= 0
    modifies: c.diag^
    example: для аргумента типа char результат 0 с ошибкой
*)
procedure Numeric*(c: CheckCtx.Ctx; a: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a), 21);
  result := TypeAt(c, a);
  if (result # Types.NoType) & ~TypeRel.IsNumeric(c.types, result) then
    CheckCtx.Fail(c, a, "numeric argument expected");
    result := Types.NoType
  end;
  assert(result >= 0, 60);
  return result
end Numeric;

(*@ purpose: Аргумент a имеет вид kind (Types.TChar, Types.TBool, Types.TSet, ...); иначе ошибка.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, a)
    modifies: c.diag^
    example: Want(c, a, Types.TChar) для аргумента типа char даёт true
*)
procedure Want*(c: CheckCtx.Ctx; a, kind: integer): boolean;
  var result: boolean; ty: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a), 21);
  ty := TypeAt(c, a);
  result := (ty # Types.NoType) & (Types.Kind(c.types, ty) = kind);
  if ~result & (ty # Types.NoType) then CheckCtx.Fail(c, a, "argument of wrong type") end;
  return result
end Want;

(*@ purpose: Аргумент a -- целое значение; иначе ошибка.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, a)
    modifies: c.diag^
    example: для аргумента типа integer результат true
*)
procedure WantInt*(c: CheckCtx.Ctx; a: integer): boolean;
  var result: boolean; ty: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a), 21);
  ty := TypeAt(c, a);
  result := (ty # Types.NoType) & TypeRel.IsInteger(c.types, ty);
  if ~result & (ty # Types.NoType) then CheckCtx.Fail(c, a, "integer argument expected") end;
  return result
end WantInt;

(*@ purpose: Аргумент a -- имя типа (объект вида OType).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, a)
    modifies: -
    example: для max(integer) аргумент integer -- имя типа
*)
procedure IsTypeArg*(c: CheckCtx.Ctx; a: integer): boolean;
  var result: boolean; o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a), 21);
  o := Sem.ObjOf(c.sem, a);
  result := (o # Symbols.NoObj) & (Symbols.Get(c.syms, o, Symbols.FKind) = Symbols.OType);
  return result
end IsTypeArg;

(*@ purpose: Узел a -- константа.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, a)
    modifies: -
    example: IsConst(c, a) для литерала 5
*)
procedure IsConst*(c: CheckCtx.Ctx; a: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a), 21);
  result := Sem.IsConst(c.sem, a);
  return result
end IsConst;

(*@ purpose: Значение константы a.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, a) & Sem.IsConst(c.sem, a)
    modifies: -
    example: Value(c, a) для литерала 5 -- 5
*)
procedure Value*(c: CheckCtx.Ctx; a: integer): longint;
  var result: longint;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a) & Sem.IsConst(c.sem, a), 21);
  result := Sem.Value(c.sem, a);
  return result
end Value;

(*@ purpose: Значение v помещается в тип ty.
    pre 20: c # nil
    pre 21: (ty >= 1) & (ty < Types.Count(c.types))
    modifies: -
    example: Fits(c, Types.TChar, 300) -- ложь
*)
procedure Fits*(c: CheckCtx.Ctx; ty: integer; v: longint): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert((ty >= 1) & (ty < Types.Count(c.types)), 21);
  result := CheckOps.Fits(c.types, ty, v);
  return result
end Fits;

end CheckArg.
