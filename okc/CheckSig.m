(*@ module: CheckSig
    kind: lib
    purpose: Проверка аргументов вызова процедуры против её сигнатуры (типа процедуры).
    note: Аргументы уже проверены, их типы взяты из Sem.
*)
module CheckSig;

import Ast, CheckAccess, CheckCtx, Sem, TypeRel, Types;

(*@ purpose: Проверить аргумент arg вызова на соответствие формальному параметру k типа ct.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, arg) & (ct >= 1) & (ct < Types.Count(c.types))
    pre 22: (k >= 0) & (k < Types.MemberCount(c.types, ct))
    modifies: c.diag^
    example: параметр var x: integer и аргумент-константа дают ошибку
*)
procedure OneArg(c: CheckCtx.Ctx; arg, ct, k: integer);
  var at, ft: integer; isVar: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, arg) & (ct >= 1) & (ct < Types.Count(c.types)), 21);
  assert((k >= 0) & (k < Types.MemberCount(c.types, ct)), 22);
  at := Sem.TypeOf(c.sem, arg);
  ft := Types.MemberType(c.types, ct, k);
  isVar := Types.MemberFlag(c.types, ct, k) = 1;
  if at = Types.NoType then (* ошибка уже сообщена *)
  elsif ~TypeRel.ArgOK(c.types, ft, at, isVar) then
    CheckCtx.Fail(c, arg, "argument does not match the parameter")
  elsif isVar & ~CheckAccess.IsVariable(c, arg) then
    CheckCtx.Fail(c, arg, "variable expected for a var parameter")
  end
end OneArg;

(*@ purpose: Проверить аргументы вызова n процедуры типа ct: число и соответствие каждого.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (ct >= 1) & (ct < Types.Count(c.types))
    pre 22: Types.Kind(c.types, ct) = Types.KProc
    modifies: c.diag^
    example: вызов P(1, 2) для P с одним параметром даёт ошибку
*)
procedure Args*(c: CheckCtx.Ctx; n, ct: integer);
  var arg, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (ct >= 1) & (ct < Types.Count(c.types)), 21);
  assert(Types.Kind(c.types, ct) = Types.KProc, 22);
  arg := Ast.Child(c.tree, n, 1); k := 0;
  (*@ invariant -: аргументы до arg проверены против первых k параметров
      variant: Ast.Count(c.tree) - arg
  *)
  while (arg # Ast.NoNode) & (k < Types.MemberCount(c.types, ct)) do
    OneArg(c, arg, ct, k);
    arg := Ast.Next(c.tree, arg); inc(k)
  end;
  if (arg # Ast.NoNode) or (k < Types.MemberCount(c.types, ct)) then
    CheckCtx.Fail(c, n, "wrong number of arguments")
  end
end Args;

end CheckSig.
