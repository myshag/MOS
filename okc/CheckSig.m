(*@ module: CheckSig
    kind: lib
    purpose: Проверка аргументов вызова процедуры против её сигнатуры (типа процедуры); у
      Machine.Adr аргумент -- любая переменная, у Machine.ProcAdr -- обработчик прерывания или
      процедура без результата с параметрами-значениями integer и longint этого модуля (Y-5).
    note: Аргументы уже проверены, их типы взяты из Sem.
*)
module CheckSig;

import Ast, CheckAccess, CheckCtx, Sem, Symbols, TypeRel, Types;

(*@ purpose: Аргумент arg типа at -- знаковая константа (например 0DX) для параметра-значения
      типа ft -- открытого массива знаков: она передаётся как строка из одного знака.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, arg) & (ft >= 1) & (ft < Types.Count(c.types))
    pre 22: (at >= 1) & (at < Types.Count(c.types))
    modifies: -
    example: Out.String(0AX) -- такой аргумент
*)
procedure CharAsString(c: CheckCtx.Ctx; arg, ft, at: integer; isVar: boolean): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, arg) & (ft >= 1) & (ft < Types.Count(c.types)), 21);
  assert((at >= 1) & (at < Types.Count(c.types)), 22);
  result := ~isVar & (Types.Kind(c.types, at) = Types.TChar) & Sem.IsConst(c.sem, arg)
    & (Types.Kind(c.types, ft) = Types.KArray) & (Types.Len(c.types, ft) = Types.Open)
    & TypeRel.IsCharArray(c.types, ft);
  return result
end CharAsString;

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
  elsif ~TypeRel.ArgOK(c.types, ft, at, isVar) & ~CharAsString(c, arg, ft, at, isVar) then
    CheckCtx.Fail(c, arg, "argument does not match the parameter")
  elsif isVar & ~CheckAccess.IsVariable(c, arg) then
    CheckCtx.Fail(c, arg, "variable expected for a var parameter")
  end
end OneArg;

(*@ purpose: Вызов n -- вызов Machine.name (docs/KERNEL.md, раздел 3).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: -
    example: IsMachine(c, n, "Adr") для Machine.Adr(buf) -- истина
*)
procedure IsMachine(c: CheckCtx.Ctx; n: integer; name: array of char): boolean;
  var result: boolean; f, q: integer; s: array 16 of char;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := false; f := Ast.Child(c.tree, n, 0);
  if (f # Ast.NoNode) & ((Ast.Kind(c.tree, f) = Ast.NIdent) or (Ast.Kind(c.tree, f) = Ast.NSelect))
      & (Ast.StringLength(c.tree, Ast.Str(c.tree, f)) < len(s)) then
    Ast.GetString(c.tree, Ast.Str(c.tree, f), s); q := Ast.Child(c.tree, f, 0);
    if (s = name) & (q # Ast.NoNode) & (Ast.Kind(c.tree, q) = Ast.NIdent)
        & (Ast.Child(c.tree, q, 0) = Ast.NoNode)
        & (Ast.StringLength(c.tree, Ast.Str(c.tree, q)) < len(s)) then
      Ast.GetString(c.tree, Ast.Str(c.tree, q), s); result := s = "Machine"
    end
  end;
  return result
end IsMachine;

(*@ purpose: Аргумент arg Machine.ProcAdr -- имя процедуры этого модуля с клаузой interrupt
      или без результата, все параметры которой -- значения integer и longint (вход задачи,
      функция, которую вызывают по адресу Machine.Call и CallIP) (Y-5).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, arg)
    modifies: -
    example: Machine.ProcAdr(Tick) для procedure Tick с interrupt -- истина
*)
procedure IsHandler(c: CheckCtx.Ctx; arg: integer): boolean;
  var result: boolean; o, t, k, m: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, arg), 21);
  result := (Ast.Kind(c.tree, arg) = Ast.NIdent) & (Ast.Child(c.tree, arg, 0) = Ast.NoNode);
  o := Symbols.NoObj;
  if result then
    o := Sem.ObjOf(c.sem, arg);
    result := (o # Symbols.NoObj) & (Symbols.Get(c.syms, o, Symbols.FKind) = Symbols.OProc)
      & (Symbols.Get(c.syms, o, Symbols.FScope) = c.modScope)
  end;
  if result & (Symbols.Get(c.syms, o, Symbols.FFlags) div Symbols.Interrupt mod 2 = 0) then
    t := short(Symbols.Get(c.syms, o, Symbols.FType));
    result := (t >= 1) & (t < Types.Count(c.types));
    if result then
      result := (Types.Kind(c.types, t) = Types.KProc) & (Types.Base(c.types, t) = Types.NoType)
    end;
    k := 0;
    (*@ invariant -: параметры до k -- значения integer или longint
        variant: Types.MemberCount(c.types, t) - k
    *)
    while result & (k < Types.MemberCount(c.types, t)) do
      m := Types.MemberType(c.types, t, k);
      result := (Types.MemberFlag(c.types, t, k) = 0) & ((m = Types.TInt) or (m = Types.TLong));
      inc(k)
    end
  end;
  return result
end IsHandler;

(*@ purpose: Проверить аргументы вызова n процедуры типа ct: число и соответствие каждого.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (ct >= 1) & (ct < Types.Count(c.types))
    pre 22: Types.Kind(c.types, ct) = Types.KProc
    modifies: c.diag^
    example: вызов P(1, 2) для P с одним параметром даёт ошибку
*)
procedure Args*(c: CheckCtx.Ctx; n, ct: integer);
  var arg, k: integer; adr, proc: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (ct >= 1) & (ct < Types.Count(c.types)), 21);
  assert(Types.Kind(c.types, ct) = Types.KProc, 22);
  arg := Ast.Child(c.tree, n, 1); k := 0; adr := IsMachine(c, n, "Adr");
  proc := IsMachine(c, n, "ProcAdr");
  (*@ invariant -: аргументы до arg проверены против первых k параметров
      variant: Ast.Count(c.tree) - arg
  *)
  while (arg # Ast.NoNode) & (k < Types.MemberCount(c.types, ct)) do
    if proc then
      if ~IsHandler(c, arg) then
        CheckCtx.Fail(c, arg,
          "Y-5: ProcAdr expects an interrupt or integer-parameter procedure of this module")
      end
    elsif ~adr then OneArg(c, arg, ct, k)
    elsif ~CheckAccess.IsVariable(c, arg) then
      CheckCtx.Fail(c, arg, "variable expected for a var parameter")
    end;
    arg := Ast.Next(c.tree, arg); inc(k)
  end;
  if (arg # Ast.NoNode) or (k < Types.MemberCount(c.types, ct)) then
    CheckCtx.Fail(c, n, "wrong number of arguments")
  end
end Args;

end CheckSig.
