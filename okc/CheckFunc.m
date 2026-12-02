(*@ module: CheckFunc
    kind: lib
    purpose: Проверка вызовов встроенных функций (abs, chr, len, max, ...).
    note: Типы аргументов берёт из Sem, поэтому аргументы вызова проверены до вызова; результат --
      тип (>= 1) или 0 при ошибке (о ней уже сообщено), логический для процедур.
*)
module CheckFunc;

import Ast, CheckArg, CheckCtx, Predef, Sem, TypeRel, Types;

(*@ purpose: Свернуть chr(a) для константного a: код должен помещаться в char.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & Ast.IsNode(c.tree, a) & Sem.IsConst(c.sem, a)
    modifies: c.diag^, c.sem^
    example: chr(65) -- константа знак 65; chr(300) -- ошибка
*)
procedure ChrConst(c: CheckCtx.Ctx; n, a: integer);
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & Ast.IsNode(c.tree, a) & Sem.IsConst(c.sem, a), 21);
  if CheckArg.Fits(c, Types.TChar, Sem.Value(c.sem, a)) then
    Sem.SetConst(c.sem, n, Sem.Value(c.sem, a))
  else
    CheckCtx.Fail(c, a, "character code out of range")
  end
end ChrConst;

(*@ purpose: Проверить chr(i): знак с кодом i; константа от константы.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: (result = Types.NoType) or (result = Types.TChar)
    modifies: c.diag^, c.sem^
    example: chr(65) -- константа типа char со значением 65
*)
procedure FnChr(c: CheckCtx.Ctx; n: integer): integer;
  var result, a: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Types.NoType;
  if CheckArg.Arity(c, n, 1, 1) then
    a := CheckArg.Arg(c, n, 0);
    if CheckArg.WantInt(c, a) then
      result := Types.TChar;
      if CheckArg.IsConst(c, a) then ChrConst(c, n, a) end
    end
  end;
  assert((result = Types.NoType) or (result = Types.TChar), 60);
  return result
end FnChr;

(*@ purpose: Проверить ord(x): код знака x типа char (или строки из одного знака).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: (result = Types.NoType) or (result = Types.TInt)
    modifies: c.diag^, c.sem^
    example: ord("A") -- константа integer со значением 65
*)
procedure FnOrd(c: CheckCtx.Ctx; n: integer): integer;
  var result, a, ty: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Types.NoType;
  if CheckArg.Arity(c, n, 1, 1) then
    a := CheckArg.Arg(c, n, 0);
    ty := CheckArg.TypeAt(c, a);
    if ty = Types.NoType then (* ошибка уже сообщена *)
    elsif (Types.Kind(c.types, ty) = Types.TChar)
        or (Types.Kind(c.types, ty) = Types.TString) & (Types.Len(c.types, ty) = 1) then
      result := Types.TInt;
      if CheckArg.IsConst(c, a) then Sem.SetConst(c.sem, n, Sem.Value(c.sem, a)) end
    else
      CheckCtx.Fail(c, a, "character expected")
    end
  end;
  assert((result = Types.NoType) or (result = Types.TInt), 60);
  return result
end FnOrd;

(*@ purpose: Проверить len(a) и len(a, d): длина массива или строки; результат integer.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: (result = Types.NoType) or (result = Types.TInt)
    modifies: c.diag^, c.sem^
    example: для a: array 8 of char длина len(a) -- константа 8
*)
procedure FnLen(c: CheckCtx.Ctx; n: integer): integer;
  var result, a, ty: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Types.NoType;
  if CheckArg.Arity(c, n, 1, 2) then
    a := CheckArg.Arg(c, n, 0);
    ty := CheckArg.TypeAt(c, a);
    if ty = Types.NoType then (* ошибка уже сообщена *)
    elsif (Types.Kind(c.types, ty) # Types.KArray) & (Types.Kind(c.types, ty) # Types.TString) then
      CheckCtx.Fail(c, a, "array expected")
    else
      result := Types.TInt;
      if (CheckArg.ArgCount(c, n) = 1) & (Types.Len(c.types, ty) >= 0) then
        Sem.SetConst(c.sem, n, Types.Len(c.types, ty))
      elsif (CheckArg.ArgCount(c, n) = 2) & ~CheckArg.WantInt(c, CheckArg.Arg(c, n, 1)) then
        result := Types.NoType
      end
    end
  end;
  assert((result = Types.NoType) or (result = Types.TInt), 60);
  return result
end FnLen;

(*@ purpose: Проверить long(x) (integer -> longint, real -> longreal) и short(x) обратно.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: long(i) для i типа integer -- longint
*)
procedure FnConv(c: CheckCtx.Ctx; n: integer; isLong: boolean): integer;
  var result, a, ty, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Types.NoType;
  if CheckArg.Arity(c, n, 1, 1) then
    a := CheckArg.Arg(c, n, 0);
    ty := CheckArg.TypeAt(c, a);
    if ty # Types.NoType then
      k := Types.Kind(c.types, ty);
      if isLong & (k = Types.TInt) then result := Types.TLong
      elsif isLong & (k = Types.TReal) then result := Types.TLongReal
      elsif ~isLong & (k = Types.TLong) then result := Types.TInt
      elsif ~isLong & (k = Types.TLongReal) then result := Types.TReal
      else CheckCtx.Fail(c, a, "argument of wrong type")
      end
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end FnConv;

(*@ purpose: Значение max или min типа ty как константа: v; ложь, если типа нет среди
      integer, longint, char, set (у вещественных значения не хранятся).
    pre 20: c # nil
    pre 21: (ty >= 1) & (ty < Types.Count(c.types))
    modifies: v
    example: MaxMin(c, Types.TChar, true, v) даёт v = 255
*)
procedure MaxMin(c: CheckCtx.Ctx; ty: integer; isMax: boolean; var v: longint): boolean;
  var result: boolean; k: integer;
begin
  assert(c # nil, 20);
  assert((ty >= 1) & (ty < Types.Count(c.types)), 21);
  k := Types.Kind(c.types, ty);
  result := true; v := 0;
  if k = Types.TInt then
    if isMax then v := 2147483647 else v := -2147483648 end
  elsif k = Types.TLong then
    if isMax then v := max(longint) else v := min(longint) end
  elsif k = Types.TChar then
    if isMax then v := 255 end
  elsif k = Types.TSet then
    if isMax then v := 31 end
  else result := false
  end;
  return result
end MaxMin;

(*@ purpose: max/min от имени типа a (тип ta): тип результата или 0 с сообщением об ошибке.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & Ast.IsNode(c.tree, a)
    pre 22: (ta >= 1) & (ta < Types.Count(c.types))
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: max(integer) -- константа 2147483647
*)
procedure OfType(c: CheckCtx.Ctx; n, a, ta: integer; isMax: boolean): integer;
  var result: integer; v: longint;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & Ast.IsNode(c.tree, a), 21);
  assert((ta >= 1) & (ta < Types.Count(c.types)), 22);
  result := ta; v := 0;
  if Types.Kind(c.types, ta) = Types.TSet then result := Types.TInt end;
  if MaxMin(c, ta, isMax, v) then Sem.SetConst(c.sem, n, v)
  elsif ~TypeRel.IsReal(c.types, ta) then
    CheckCtx.Fail(c, a, "basic type expected"); result := Types.NoType
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end OfType;

(*@ purpose: max/min от двух значений типов ta и tb: общий тип или 0 с сообщением об ошибке.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (ta >= 1) & (ta < Types.Count(c.types)) & (tb >= 1) & (tb < Types.Count(c.types))
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^
    example: max(a, b) для integer и longint -- longint
*)
procedure OfPair(c: CheckCtx.Ctx; n, ta, tb: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((ta >= 1) & (ta < Types.Count(c.types)) & (tb >= 1) & (tb < Types.Count(c.types)), 22);
  result := TypeRel.Common(c.types, ta, tb);
  if (Types.Kind(c.types, ta) = Types.TChar) & (Types.Kind(c.types, tb) = Types.TChar) then
    result := ta
  end;
  if result = Types.NoType then CheckCtx.Fail(c, n, "arguments of wrong type") end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end OfPair;

(*@ purpose: Проверить max и min: от типа (max(integer)) или от двух чисел либо знаков.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: max(integer) -- константа 2147483647; max(a, b) -- общий тип a и b
*)
procedure FnMaxMin(c: CheckCtx.Ctx; n: integer; isMax: boolean): integer;
  var result, a, ta, tb: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Types.NoType;
  if CheckArg.Arity(c, n, 1, 2) then
    a := CheckArg.Arg(c, n, 0); ta := Sem.TypeOf(c.sem, a);
    if ta = Types.NoType then (* ошибка уже сообщена *)
    elsif CheckArg.ArgCount(c, n) = 2 then
      tb := Sem.TypeOf(c.sem, CheckArg.Arg(c, n, 1));
      if tb # Types.NoType then result := OfPair(c, n, ta, tb) end
    elsif CheckArg.IsTypeArg(c, a) then result := OfType(c, n, a, ta, isMax)
    else CheckCtx.Fail(c, a, "type name expected")
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end FnMaxMin;

(*@ purpose: Проверить abs, cap, entier и odd -- функции с одним аргументом.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (id = Predef.BAbs) or (id = Predef.BCap) or (id = Predef.BEntier) or (id = Predef.BOdd)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^
    example: abs(x) для x типа real -- real
*)
procedure FnUnary(c: CheckCtx.Ctx; n, id: integer): integer;
  var result, a: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((id = Predef.BAbs) or (id = Predef.BCap) or (id = Predef.BEntier)
      or (id = Predef.BOdd), 22);
  result := Types.NoType;
  if CheckArg.Arity(c, n, 1, 1) then
    a := CheckArg.Arg(c, n, 0);
    if id = Predef.BAbs then result := CheckArg.Numeric(c, a)
    elsif id = Predef.BCap then
      if CheckArg.Want(c, a, Types.TChar) then result := Types.TChar end
    elsif id = Predef.BOdd then
      if CheckArg.WantInt(c, a) then result := Types.TBool end
    elsif CheckArg.Numeric(c, a) # Types.NoType then
      if TypeRel.IsReal(c.types, CheckArg.TypeAt(c, a)) then result := Types.TLong
      else CheckCtx.Fail(c, a, "real argument expected")
      end
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end FnUnary;

(*@ purpose: Проверить вызов встроенной функции id; тип результата записывается в Sem.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (id >= Predef.BAbs) & (id <= Predef.BShort)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: len(a) -- integer
*)
procedure Func*(c: CheckCtx.Ctx; n, id: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((id >= Predef.BAbs) & (id <= Predef.BShort), 22);
  if id = Predef.BChr then result := FnChr(c, n)
  elsif id = Predef.BOrd then result := FnOrd(c, n)
  elsif id = Predef.BLen then result := FnLen(c, n)
  elsif id = Predef.BLong then result := FnConv(c, n, true)
  elsif id = Predef.BShort then result := FnConv(c, n, false)
  elsif id = Predef.BMax then result := FnMaxMin(c, n, true)
  elsif id = Predef.BMin then result := FnMaxMin(c, n, false)
  else result := FnUnary(c, n, id)
  end;
  if result # Types.NoType then Sem.SetType(c.sem, n, result) end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Func;

end CheckFunc.
