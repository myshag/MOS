(*@ module: CheckProc
    kind: lib
    purpose: Проверка вызовов встроенных процедур (assert, inc, new, dispose, ...).
    note: Типы аргументов берёт из Sem, поэтому аргументы вызова проверены до вызова; результат --
      тип (>= 1) или 0 при ошибке (о ней уже сообщено), логический для процедур.
*)
module CheckProc;

import Ast, CheckAccess, CheckArg, CheckCtx, Predef, TypeRel, Types;

(*@ purpose: Проверить assert(b) и assert(b, code), halt(code): булево условие и целая константа.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (id = Predef.BAssert) or (id = Predef.BHalt)
    modifies: c.diag^
    example: assert(x > 0, 20)
*)
procedure PrAssert(c: CheckCtx.Ctx; n, id: integer): boolean;
  var result: boolean; a, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((id = Predef.BAssert) or (id = Predef.BHalt), 22);
  result := false;
  if id = Predef.BAssert then result := CheckArg.Arity(c, n, 1, 2)
  else result := CheckArg.Arity(c, n, 1, 1)
  end;
  if result then
    k := 0;
    if id = Predef.BAssert then
      result := CheckArg.Want(c, CheckArg.Arg(c, n, 0), Types.TBool);
      k := 1
    end;
    if result & (CheckArg.ArgCount(c, n) > k) then
      a := CheckArg.Arg(c, n, k);
      result := CheckArg.WantInt(c, a);
      if result & ~CheckArg.IsConst(c, a) then
        CheckCtx.Fail(c, a, "constant expected"); result := false
      end
    end
  end;
  return result
end PrAssert;

(*@ purpose: Проверить шаг b для inc/dec целой переменной a: целое не шире типа a, константа --
      в диапазоне типа a.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, a) & Ast.IsNode(c.tree, b)
    pre 22: TypeRel.IsInteger(c.types, CheckArg.TypeAt(c, a))
    modifies: c.diag^
    example: шаг l (longint) для i (integer) -- ошибка
*)
procedure Step(c: CheckCtx.Ctx; a, b: integer): boolean;
  var result: boolean; ta: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a) & Ast.IsNode(c.tree, b), 21);
  assert(TypeRel.IsInteger(c.types, CheckArg.TypeAt(c, a)), 22);
  ta := CheckArg.TypeAt(c, a);
  result := CheckArg.WantInt(c, b);
  if ~result then (* ошибка уже сообщена *)
  elsif CheckArg.IsConst(c, b) then
    result := CheckArg.Fits(c, ta, CheckArg.Value(c, b));
    if ~result then CheckCtx.Fail(c, b, "constant out of range") end
  elsif TypeRel.Common(c.types, ta, CheckArg.TypeAt(c, b)) # ta then
    CheckCtx.Fail(c, b, "argument of wrong type"); result := false
  end;
  return result
end Step;

(*@ purpose: Проверить inc(v), inc(v, n), dec(v), dec(v, n): v -- целая переменная, n -- целое
      не шире типа v (константа -- помещается в тип v).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: c.diag^
    example: inc(i), dec(i, 2)
*)
procedure PrIncDec(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean; a: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := CheckArg.Arity(c, n, 1, 2);
  if result then
    a := CheckArg.Arg(c, n, 0);
    result := CheckArg.WantInt(c, a);
    if result & ~CheckAccess.IsVariable(c, a) then
      CheckCtx.Fail(c, a, "variable expected"); result := false
    end;
    if result & (CheckArg.ArgCount(c, n) = 2) then result := Step(c, a, CheckArg.Arg(c, n, 1)) end
  end;
  return result
end PrIncDec;

(*@ purpose: Проверить incl(s, i) и excl(s, i): s -- переменная типа set, i -- целое
      (константа -- от 0 до 31).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: c.diag^
    example: incl(s, 3)
*)
procedure PrInclExcl(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean; a, b: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := CheckArg.Arity(c, n, 2, 2);
  if result then
    a := CheckArg.Arg(c, n, 0);
    result := CheckArg.Want(c, a, Types.TSet);
    if result & ~CheckAccess.IsVariable(c, a) then
      CheckCtx.Fail(c, a, "variable expected"); result := false
    end;
    b := CheckArg.Arg(c, n, 1);
    if result then result := CheckArg.WantInt(c, b) end;
    if result & CheckArg.IsConst(c, b) & ((CheckArg.Value(c, b) < 0) or (CheckArg.Value(c, b) > 31))
    then
      CheckCtx.Fail(c, b, "set element out of range"); result := false
    end
  end;
  return result
end PrInclExcl;

(*@ purpose: Число открытых размерностей массива типа ty (подряд вложенные открытые массивы).
    pre 20: c # nil
    pre 21: (ty >= 1) & (ty < Types.Count(c.types))
    post 60: result >= 0
    modifies: -
    example: для array of array of char результат 2 (внутренний -- закрытый: 1)
*)
procedure OpenDims(c: CheckCtx.Ctx; ty: integer): integer;
  var result, t: integer;
begin
  assert(c # nil, 20);
  assert((ty >= 1) & (ty < Types.Count(c.types)), 21);
  result := 0; t := ty;
  (*@ invariant -: result -- число открытых размерностей среди внешних вложений до t
      variant: t
  *)
  while (Types.Kind(c.types, t) = Types.KArray) & (Types.Len(c.types, t) = Types.Open) do
    inc(result); t := Types.Base(c.types, t)
  end;
  assert(result >= 0, 60);
  return result
end OpenDims;

(*@ purpose: Проверить new(p) и new(p, d1, ...): p -- переменная-указатель; для указателя на
      открытый массив по одному целому аргументу на каждую открытую размерность.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: c.diag^
    example: new(p), new(a, 10) для a: pointer to array of integer
*)
procedure PrNew(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean; a, ty, dims, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := CheckArg.ArgCount(c, n) >= 1;
  if ~result then CheckCtx.Fail(c, n, "wrong number of arguments")
  else
    a := CheckArg.Arg(c, n, 0);
    result := CheckArg.Want(c, a, Types.KPointer);
    if result & ~CheckAccess.IsVariable(c, a) then
      CheckCtx.Fail(c, a, "variable expected"); result := false
    end;
    if result then
      ty := Types.Base(c.types, CheckArg.TypeAt(c, a));
      dims := OpenDims(c, ty);
      result := CheckArg.ArgCount(c, n) = dims + 1;
      if ~result then CheckCtx.Fail(c, n, "wrong number of arguments") end;
      k := 1;
      (*@ invariant -: размерности 1..k-1 проверены
          variant: CheckArg.ArgCount(c, n) - k
      *)
      while result & (k < CheckArg.ArgCount(c, n)) do
        result := CheckArg.WantInt(c, CheckArg.Arg(c, n, k)); inc(k)
      end
    end
  end;
  return result
end PrNew;

(*@ purpose: Проверить dispose(p): p -- переменная линейного указателя или конца канала (X-6).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: c.diag^
    example: dispose(line)
*)
procedure PrDispose(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean; a: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := CheckArg.Arity(c, n, 1, 1);
  if result then
    a := CheckArg.Arg(c, n, 0);
    result := CheckArg.TypeAt(c, a) # Types.NoType;
    if result & ~TypeRel.IsLinearPtr(c.types, CheckArg.TypeAt(c, a)) then
      CheckCtx.Fail(c, a, "linear pointer expected"); result := false
    end;
    if result & ~CheckAccess.IsVariable(c, a) then
      CheckCtx.Fail(c, a, "variable expected"); result := false
    end
  end;
  return result
end PrDispose;

(*@ purpose: Проверить copy(src, dst): src -- строка или массив знаков,
      dst -- переменная-массив знаков.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: c.diag^
    example: copy("abc", s)
*)
procedure PrCopy(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean; a, b, ta, tb: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := CheckArg.Arity(c, n, 2, 2);
  if result then
    a := CheckArg.Arg(c, n, 0); b := CheckArg.Arg(c, n, 1);
    ta := CheckArg.TypeAt(c, a); tb := CheckArg.TypeAt(c, b);
    result := (ta # Types.NoType) & (tb # Types.NoType);
    if result
        & ~((Types.Kind(c.types, ta) = Types.TString) or TypeRel.IsCharArray(c.types, ta)) then
      CheckCtx.Fail(c, a, "string expected"); result := false
    end;
    if result & ~(TypeRel.IsCharArray(c.types, tb) & CheckAccess.IsVariable(c, b)) then
      CheckCtx.Fail(c, b, "variable array of char expected"); result := false
    end
  end;
  return result
end PrCopy;

(*@ purpose: Проверить вызов встроенной процедуры id.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (id >= Predef.BAssert) & (id <= Predef.BDispose)
    modifies: c.diag^
    example: inc(i)
*)
procedure Proc*(c: CheckCtx.Ctx; n, id: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((id >= Predef.BAssert) & (id <= Predef.BDispose), 22);
  if (id = Predef.BAssert) or (id = Predef.BHalt) then result := PrAssert(c, n, id)
  elsif (id = Predef.BInc) or (id = Predef.BDec) then result := PrIncDec(c, n)
  elsif (id = Predef.BIncl) or (id = Predef.BExcl) then result := PrInclExcl(c, n)
  elsif id = Predef.BNew then result := PrNew(c, n)
  elsif id = Predef.BDispose then result := PrDispose(c, n)
  else result := PrCopy(c, n)
  end;
  return result
end Proc;

end CheckProc.
