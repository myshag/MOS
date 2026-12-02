(*@ module: CheckBuiltin
    kind: lib
    purpose: Проверка вызовов встроенных процедур и функций по типам проверенных аргументов.
    note: Типы аргументов берёт из Sem, поэтому аргументы вызова проверены до Check; аргумент-тип
      (max(integer)) имеет объект вида OType. Результат Check -- тип значения (>= 1), NoResult для
      собственно процедуры или 0 при ошибке (о ней уже сообщено). Константы max и min типов,
      chr и ord от констант записываются в Sem как значения узла вызова.
*)
module CheckBuiltin;

import Ast, CheckAccess, CheckCtx, CheckOps, Predef, Sem, Symbols, TypeRel, Types;

const
  NoResult* = -1;    (* вызов собственно процедуры: значения нет *)

(*@ purpose: Число аргументов вызова n.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: result >= 0
    modifies: -
    example: для f(a, b) результат 2
*)
procedure ArgCount(c: CheckCtx.Ctx; n: integer): integer;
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
procedure Arg(c: CheckCtx.Ctx; n, i: integer): integer;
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
procedure Arity(c: CheckCtx.Ctx; n, low, high: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert(low <= high, 22);
  result := (ArgCount(c, n) >= low) & (ArgCount(c, n) <= high);
  if ~result then CheckCtx.Fail(c, n, "wrong number of arguments") end;
  return result
end Arity;

(*@ purpose: Тип аргумента a (0, если он ошибочный или это тип-аргумент).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, a)
    post 60: result >= 0
    modifies: -
    example: для переменной типа integer результат Types.TInt
*)
procedure TypeAt(c: CheckCtx.Ctx; a: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a), 21);
  result := Sem.TypeOf(c.sem, a);
  if Sem.ObjOf(c.sem, a) # Symbols.NoObj then
    if Symbols.Get(c.syms, Sem.ObjOf(c.sem, a), Symbols.FKind) = Symbols.OType then
      result := Types.NoType
    end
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
procedure Numeric(c: CheckCtx.Ctx; a: integer): integer;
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
procedure Want(c: CheckCtx.Ctx; a, kind: integer): boolean;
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
procedure WantInt(c: CheckCtx.Ctx; a: integer): boolean;
  var result: boolean; ty: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a), 21);
  ty := TypeAt(c, a);
  result := (ty # Types.NoType) & TypeRel.IsInteger(c.types, ty);
  if ~result & (ty # Types.NoType) then CheckCtx.Fail(c, a, "integer argument expected") end;
  return result
end WantInt;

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
  if Arity(c, n, 1, 1) then
    a := Arg(c, n, 0);
    if WantInt(c, a) then
      result := Types.TChar;
      if Sem.IsConst(c.sem, a) then
        if CheckOps.Fits(c.types, Types.TChar, Sem.Value(c.sem, a)) then
          Sem.SetConst(c.sem, n, Sem.Value(c.sem, a))
        else
          CheckCtx.Fail(c, a, "character code out of range")
        end
      end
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
  if Arity(c, n, 1, 1) then
    a := Arg(c, n, 0);
    ty := TypeAt(c, a);
    if ty # Types.NoType then
      if (Types.Kind(c.types, ty) = Types.TChar)
          or (Types.Kind(c.types, ty) = Types.TString) & (Types.Len(c.types, ty) = 1) then
        result := Types.TInt;
        if Sem.IsConst(c.sem, a) then Sem.SetConst(c.sem, n, Sem.Value(c.sem, a)) end
      else
        CheckCtx.Fail(c, a, "character expected")
      end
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
  if Arity(c, n, 1, 2) then
    a := Arg(c, n, 0);
    ty := TypeAt(c, a);
    if ty # Types.NoType then
      if (Types.Kind(c.types, ty) = Types.KArray) or (Types.Kind(c.types, ty) = Types.TString) then
        result := Types.TInt;
        if (ArgCount(c, n) = 1) & (Types.Len(c.types, ty) >= 0) then
          Sem.SetConst(c.sem, n, Types.Len(c.types, ty))
        end;
        if (ArgCount(c, n) = 2) & ~WantInt(c, Arg(c, n, 1)) then result := Types.NoType end
      else
        CheckCtx.Fail(c, a, "array expected")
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
  if Arity(c, n, 1, 1) then
    a := Arg(c, n, 0);
    ty := TypeAt(c, a);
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

(*@ purpose: Проверить max и min: от типа (max(integer)) или от двух чисел либо знаков.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: max(integer) -- константа 2147483647; max(a, b) -- общий тип a и b
*)
procedure FnMaxMin(c: CheckCtx.Ctx; n: integer; isMax: boolean): integer;
  var result, a, b, ta, tb: integer; v: longint;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Types.NoType;
  if Arity(c, n, 1, 2) then
    a := Arg(c, n, 0); ta := Sem.TypeOf(c.sem, a);
    if (ArgCount(c, n) = 1) & (ta # Types.NoType) then
      if (Sem.ObjOf(c.sem, a) # Symbols.NoObj)
          & (Symbols.Get(c.syms, Sem.ObjOf(c.sem, a), Symbols.FKind) = Symbols.OType) then
        result := ta;
        if Types.Kind(c.types, ta) = Types.TSet then result := Types.TInt end;
        if MaxMin(c, ta, isMax, v) then Sem.SetConst(c.sem, n, v)
        elsif ~TypeRel.IsReal(c.types, ta) then
          CheckCtx.Fail(c, a, "basic type expected"); result := Types.NoType
        end
      else CheckCtx.Fail(c, a, "type name expected")
      end
    elsif ArgCount(c, n) = 2 then
      b := Arg(c, n, 1); tb := Sem.TypeOf(c.sem, b);
      if (ta # Types.NoType) & (tb # Types.NoType) then
        result := TypeRel.Common(c.types, ta, tb);
        if (Types.Kind(c.types, ta) = Types.TChar)
            & (Types.Kind(c.types, tb) = Types.TChar) then
          result := ta
        end;
        if result = Types.NoType then CheckCtx.Fail(c, n, "arguments of wrong type") end
      end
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
  assert((id = Predef.BAbs) or (id = Predef.BCap) or (id = Predef.BEntier) or (id = Predef.BOdd), 22);
  result := Types.NoType;
  if Arity(c, n, 1, 1) then
    a := Arg(c, n, 0);
    if id = Predef.BAbs then result := Numeric(c, a)
    elsif id = Predef.BCap then
      if Want(c, a, Types.TChar) then result := Types.TChar end
    elsif id = Predef.BOdd then
      if WantInt(c, a) then result := Types.TBool end
    elsif Numeric(c, a) # Types.NoType then
      if TypeRel.IsReal(c.types, TypeAt(c, a)) then result := Types.TLong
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
procedure Func(c: CheckCtx.Ctx; n, id: integer): integer;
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
  if result # Types.NoType then Sem.Set(c.sem, n, result, Symbols.NoObj) end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Func;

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
  if id = Predef.BAssert then result := Arity(c, n, 1, 2) else result := Arity(c, n, 1, 1) end;
  if result then
    k := 0;
    if id = Predef.BAssert then
      result := Want(c, Arg(c, n, 0), Types.TBool);
      k := 1
    end;
    if result & (ArgCount(c, n) > k) then
      a := Arg(c, n, k);
      result := WantInt(c, a);
      if result & ~Sem.IsConst(c.sem, a) then
        CheckCtx.Fail(c, a, "constant expected"); result := false
      end
    end
  end;
  return result
end PrAssert;

(*@ purpose: Проверить inc(v), inc(v, n), dec(v), dec(v, n): v -- целая переменная, n -- целое.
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
  result := Arity(c, n, 1, 2);
  if result then
    a := Arg(c, n, 0);
    result := WantInt(c, a);
    if result & ~CheckAccess.IsVariable(c, a) then
      CheckCtx.Fail(c, a, "variable expected"); result := false
    end;
    if result & (ArgCount(c, n) = 2) then result := WantInt(c, Arg(c, n, 1)) end
  end;
  return result
end PrIncDec;

(*@ purpose: Проверить incl(s, i) и excl(s, i): s -- переменная типа set, i -- целое.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: c.diag^
    example: incl(s, 3)
*)
procedure PrInclExcl(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean; a: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Arity(c, n, 2, 2);
  if result then
    a := Arg(c, n, 0);
    result := Want(c, a, Types.TSet);
    if result & ~CheckAccess.IsVariable(c, a) then
      CheckCtx.Fail(c, a, "variable expected"); result := false
    end;
    if result then result := WantInt(c, Arg(c, n, 1)) end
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
  result := ArgCount(c, n) >= 1;
  if ~result then CheckCtx.Fail(c, n, "wrong number of arguments")
  else
    a := Arg(c, n, 0);
    result := Want(c, a, Types.KPointer);
    if result & ~CheckAccess.IsVariable(c, a) then
      CheckCtx.Fail(c, a, "variable expected"); result := false
    end;
    if result then
      ty := Types.Base(c.types, Sem.TypeOf(c.sem, a));
      dims := OpenDims(c, ty);
      result := ArgCount(c, n) = dims + 1;
      if ~result then CheckCtx.Fail(c, n, "wrong number of arguments") end;
      k := 1;
      (*@ invariant -: размерности 1..k-1 проверены
          variant: ArgCount(c, n) - k
      *)
      while result & (k < ArgCount(c, n)) do
        result := WantInt(c, Arg(c, n, k)); inc(k)
      end
    end
  end;
  return result
end PrNew;

(*@ purpose: Проверить copy(src, dst): src -- строка или массив знаков, dst -- переменная-массив знаков.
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
  result := Arity(c, n, 2, 2);
  if result then
    a := Arg(c, n, 0); b := Arg(c, n, 1);
    ta := TypeAt(c, a); tb := TypeAt(c, b);
    result := (ta # Types.NoType) & (tb # Types.NoType);
    if result & ~((Types.Kind(c.types, ta) = Types.TString) or TypeRel.IsCharArray(c.types, ta)) then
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
    pre 22: (id >= Predef.BAssert) & (id <= Predef.BNew)
    modifies: c.diag^
    example: inc(i)
*)
procedure Proc(c: CheckCtx.Ctx; n, id: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((id >= Predef.BAssert) & (id <= Predef.BNew), 22);
  if (id = Predef.BAssert) or (id = Predef.BHalt) then result := PrAssert(c, n, id)
  elsif (id = Predef.BInc) or (id = Predef.BDec) then result := PrIncDec(c, n)
  elsif (id = Predef.BIncl) or (id = Predef.BExcl) then result := PrInclExcl(c, n)
  elsif id = Predef.BNew then result := PrNew(c, n)
  else result := PrCopy(c, n)
  end;
  return result
end Proc;

(*@ purpose: Проверить вызов встроенной id по уже проверенным аргументам вызова n: тип значения
      функции, NoResult для процедуры, 0 при ошибке.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (id >= Predef.BAssert) & (id <= Predef.MaxBuiltin)
    post 60: (result >= NoResult) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: Check для inc(i) даёт NoResult
*)
procedure Check*(c: CheckCtx.Ctx; n, id: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((id >= Predef.BAssert) & (id <= Predef.MaxBuiltin), 22);
  if id >= Predef.BAbs then result := Func(c, n, id)
  elsif Proc(c, n, id) then result := NoResult
  else result := Types.NoType
  end;
  assert((result >= NoResult) & (result < Types.Count(c.types)), 60);
  return result
end Check;

end CheckBuiltin.
