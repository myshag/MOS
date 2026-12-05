(*@ module: CheckData
    kind: lib
    purpose: Проверка описаний констант, переменных и импорта; регистрация проверенного модуля.
    note: Объекты объявляются в текущей области c.scope. Константа с вычисленным значением
      получает Aux = 1 и значение в Value; строковая или вещественная константа -- Aux = 2 и в
      Value номер узла её выражения из литералов (для генерации кода). Реестр модулей --
      область таблицы символов с объектами вида OModule, у которых Aux -- область описаний
      модуля.
*)
module CheckData;

import Ast, CheckCtx, CheckExpr, CheckType, Sem, Symbols, Types;

const
  Known* = 1;     (* Aux константы: значение в Value *)
  Literal* = 2;   (* Aux константы: Value -- узел её выражения из литералов *)

(*@ purpose: Выражение e строкового или вещественного типа составлено из литерала или
      константы-литерала (Aux = Literal) под знаками унарных плюса и минуса.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, e)
    modifies: -
    example: "abc", -1.5 и -R для константы R = 1.5 -- такие выражения
*)
procedure IsLiteral(c: CheckCtx.Ctx; e: integer): boolean;
  var result: boolean; k, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, e), 21);
  (*@ invariant -: e -- операнд всех снятых унарных знаков
      variant: e
  *)
  while (Ast.Kind(c.tree, e) = Ast.NUnary) & (Ast.Child(c.tree, e, 0) # Ast.NoNode)
      & (Ast.Child(c.tree, e, 0) < e) do
    e := Ast.Child(c.tree, e, 0)
  end;
  k := Ast.Kind(c.tree, e);
  o := Sem.ObjOf(c.sem, e);
  result := (k = Ast.NStringLit) or (k = Ast.NRealLit);
  if ~result & (o # Symbols.NoObj) then
    result := (Symbols.Get(c.syms, o, Symbols.FKind) = Symbols.OConst)
      & (Symbols.Get(c.syms, o, Symbols.FAux) = Literal)
  end;
  return result
end IsLiteral;

(*@ purpose: Проверить описание константы n и объявить её с типом и значением выражения.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NConstDecl)
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^
    example: const N = 10 -- константа integer со значением 10
*)
procedure Const*(c: CheckCtx.Ctx; n: integer);
  var e, t, o, errs: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NConstDecl), 21);
  e := Ast.Child(c.tree, n, 0);
  errs := CheckCtx.Errors(c);
  t := CheckExpr.Expr(c, e);
  o := CheckCtx.Declare(c, n, Symbols.OConst, t, Ast.Val(c.tree, n) = 1);
  if (o = Symbols.NoObj) or (t = Types.NoType) then (* ошибка уже сообщена *)
  elsif Sem.IsConst(c.sem, e) then
    Symbols.Set(c.syms, o, Symbols.FValue, Sem.Value(c.sem, e));
    Symbols.Set(c.syms, o, Symbols.FAux, Known)
  elsif IsLiteral(c, e) then
    Symbols.Set(c.syms, o, Symbols.FValue, e);
    Symbols.Set(c.syms, o, Symbols.FAux, Literal)
  elsif CheckCtx.Errors(c) = errs then CheckCtx.Fail(c, e, "constant expression expected")
  end
end Const;

(*@ purpose: Проверить описание переменной n и объявить её; открытый массив -- ошибка.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NVarDecl)
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^
    example: var x: integer -- переменная типа integer
*)
procedure Var*(c: CheckCtx.Ctx; n: integer);
  var tn, t, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NVarDecl), 21);
  tn := Ast.Child(c.tree, n, 0);
  t := CheckType.Resolve(c, tn, false);
  if (t # Types.NoType) & (Types.Kind(c.types, t) = Types.KArray)
      & (Types.Len(c.types, t) = Types.Open) then
    CheckCtx.Fail(c, tn, "open array as a variable type"); t := Types.NoType
  end;
  o := CheckCtx.Declare(c, n, Symbols.OVar, t, Ast.Val(c.tree, n) = 1)
end Var;

(*@ purpose: Объявить в текущей области параметр из узла p по сигнатуре sig.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NParam)
    pre 22: (sig >= 1) & (sig < Types.Count(c.types)) & (Types.Kind(c.types, sig) = Types.KProc)
    modifies: c.names^, c.syms^, c.sem^
    example: параметр var b: char становится объектом вида OVarParam
*)
procedure Param*(c: CheckCtx.Ctx; p, sig: integer);
  var id, k, kind, ty, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NParam), 21);
  assert((sig >= 1) & (sig < Types.Count(c.types)) & (Types.Kind(c.types, sig) = Types.KProc), 22);
  id := CheckCtx.NameId(c, p);
  k := -1;
  if id >= 0 then k := Types.FindMember(c.types, sig, id) end;
  if (k >= 0) & (Symbols.ObjCount(c.syms) < Symbols.MaxObjects) then
    if Symbols.Find(c.syms, c.scope, id) = Symbols.NoObj then
      kind := Symbols.OParam;
      if Types.MemberFlag(c.types, sig, k) = 1 then kind := Symbols.OVarParam end;
      ty := Types.MemberType(c.types, sig, k);
      o := Symbols.Add(c.syms, c.scope, kind, id, ty);
      Sem.Set(c.sem, p, ty, o)
    end
  end
end Param;

(*@ purpose: Проверить импорт n: модуль есть в реестре registry; объявить его имя в c.scope.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NImport)
    pre 22: (registry >= Symbols.Universe) & (registry < Symbols.ScopeCount(c.syms))
    modifies: c.diag^, c.names^, c.syms^, c.sem^
    example: import Out при Out в реестре объявляет имя Out; неизвестный модуль тоже объявляется
      (с Aux = 0), чтобы обращения к нему не давали лишних ошибок
*)
procedure Import*(c: CheckCtx.Ctx; n, registry: integer);
  var id, m, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NImport), 21);
  assert((registry >= Symbols.Universe) & (registry < Symbols.ScopeCount(c.syms)), 22);
  id := CheckCtx.NameId(c, n);
  m := Symbols.NoObj;
  if id >= 0 then m := Symbols.Find(c.syms, registry, id) end;
  if m = Symbols.NoObj then
    CheckCtx.Fail(c, n, "unknown module");
    o := CheckCtx.Declare(c, n, Symbols.OModule, Types.NoType, false) (* Aux = 0: без области *)
  else
    o := CheckCtx.Declare(c, n, Symbols.OModule, Types.NoType, false);
    if o # Symbols.NoObj then
      Symbols.Set(c.syms, o, Symbols.FAux, Symbols.Get(c.syms, m, Symbols.FAux))
    end
  end
end Import;

(*@ purpose: Добавить проверенный модуль root (его область -- c.modScope) в реестр registry.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule)
    pre 22: (registry >= Symbols.Universe) & (registry < Symbols.ScopeCount(c.syms))
    modifies: c.diag^, c.names^, c.syms^
    example: после Register модуль M можно импортировать в следующих модулях
*)
procedure Register*(c: CheckCtx.Ctx; root, registry: integer);
  var id, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule), 21);
  assert((registry >= Symbols.Universe) & (registry < Symbols.ScopeCount(c.syms)), 22);
  id := CheckCtx.NameId(c, root);
  if id < 0 then CheckCtx.Fail(c, root, "invalid name")
  elsif Symbols.Find(c.syms, registry, id) # Symbols.NoObj then
    CheckCtx.Fail(c, root, "duplicate module")
  elsif Symbols.ObjCount(c.syms) >= Symbols.MaxObjects then
    CheckCtx.Fail(c, root, "too many declarations")
  else
    o := Symbols.Add(c.syms, registry, Symbols.OModule, id, Types.NoType);
    Symbols.Set(c.syms, o, Symbols.FAux, c.modScope)
  end
end Register;

end CheckData.
