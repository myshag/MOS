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

import Ast, CheckAccess, CheckBuiltin, CheckCtx, CheckOps, Scan, Sem, Symbols, TypeRel, Types;

const
  NoResult* = CheckBuiltin.NoResult;
  NameBuf = 256;

(*@ purpose: Объект o имеет вид из диапазона [lo, hi].
    pre 20: c # nil
    pre 21: (o >= 1) & (o < Symbols.ObjCount(c.syms))
    modifies: -
    example: KindIs(c, o, Symbols.OVar, Symbols.OVarParam)
*)
procedure KindIs(c: CheckCtx.Ctx; o, lo, hi: integer): boolean;
  var result: boolean; k: integer;
begin
  assert(c # nil, 20);
  assert((o >= 1) & (o < Symbols.ObjCount(c.syms)), 21);
  k := short(Symbols.Get(c.syms, o, Symbols.FKind));
  result := (k >= lo) & (k <= hi);
  return result
end KindIs;

(*@ purpose: Записать в Sem использование объекта o в узле n; результат -- тип узла (0 у модуля и
      встроенной). Константа с известным значением (Aux = 1) отмечается константой узла.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (o >= 1) & (o < Symbols.ObjCount(c.syms))
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.sem^
    example: для объекта-константы 10 типа integer узел n получает тип integer и значение 10
*)
procedure UseObj(c: CheckCtx.Ctx; n, o: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (o >= 1) & (o < Symbols.ObjCount(c.syms)), 21);
  if KindIs(c, o, Symbols.OModule, Symbols.OBuiltin) then result := Types.NoType
  else result := short(Symbols.Get(c.syms, o, Symbols.FType))
  end;
  Sem.Set(c.sem, n, result, o);
  if KindIs(c, o, Symbols.OConst, Symbols.OConst) & (Symbols.Get(c.syms, o, Symbols.FAux) = 1) then
    Sem.SetConst(c.sem, n, Symbols.Get(c.syms, o, Symbols.FValue))
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end UseObj;

(*@ purpose: Проверить, что имя из узла n объявлено; вернуть объект или NoObj (с ошибкой).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: (result = Symbols.NoObj) or (result < Symbols.ObjCount(c.syms))
    modifies: c.diag^, c.names^
    example: для необъявленного имени результат NoObj и ошибка
*)
procedure Declared(c: CheckCtx.Ctx; n: integer): integer;
  var result, id: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Symbols.NoObj;
  id := CheckCtx.NameId(c, n);
  if id >= 0 then result := Symbols.Lookup(c.syms, c.scope, id) end;
  if result = Symbols.NoObj then CheckCtx.Fail(c, n, "undeclared identifier") end;
  assert((result = Symbols.NoObj) or (result < Symbols.ObjCount(c.syms)), 60);
  return result
end Declared;

(*@ purpose: Проверить имя: найти объект и записать его использование.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NIdent)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.sem^
    example: для переменной типа integer результат Types.TInt
*)
procedure Ident(c: CheckCtx.Ctx; n: integer): integer;
  var result, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NIdent), 21);
  result := Types.NoType;
  o := Declared(c, n);
  if o # Symbols.NoObj then result := UseObj(c, n, o) end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Ident;

(*@ purpose: Записать тип строкового литерала n; строка из одного знака -- константа с кодом знака.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NStringLit)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.types^, c.sem^
    example: "ab" -- тип строки длины 2
*)
procedure StringLit(c: CheckCtx.Ctx; n: integer): integer;
  var result, k: integer; s: array CheckCtx.MaxStrLen + 1 of char;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NStringLit), 21);
  result := Types.NoType;
  k := Ast.StringLength(c.tree, Ast.Str(c.tree, n));
  if k > CheckCtx.MaxStrLen then CheckCtx.Fail(c, n, "string literal is too long")
  elsif Types.CanMake(c.types, 0) then
    result := CheckCtx.StrType(c, k);
    Sem.Set(c.sem, n, result, Symbols.NoObj);
    Ast.GetString(c.tree, Ast.Str(c.tree, n), s);
    if k = 1 then Sem.SetConst(c.sem, n, ord(s[0])) end
  else CheckCtx.Fail(c, n, "too many types")
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end StringLit;

(*@ purpose: Проверить литерал n (число, вещественное, знак, строка, nil).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (Ast.Kind(c.tree, n) >= Ast.NIntLit) & (Ast.Kind(c.tree, n) <= Ast.NNil)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.types^, c.sem^
    example: литерал 5 -- integer со значением 5
*)
procedure Literal(c: CheckCtx.Ctx; n: integer): integer;
  var result, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((Ast.Kind(c.tree, n) >= Ast.NIntLit) & (Ast.Kind(c.tree, n) <= Ast.NNil), 22);
  k := Ast.Kind(c.tree, n);
  if k = Ast.NIntLit then
    if CheckOps.Fits(c.types, Types.TInt, Ast.Val(c.tree, n)) then result := Types.TInt
    else result := Types.TLong
    end;
    Sem.Set(c.sem, n, result, Symbols.NoObj);
    Sem.SetConst(c.sem, n, Ast.Val(c.tree, n))
  elsif k = Ast.NRealLit then
    result := Types.TReal; Sem.Set(c.sem, n, result, Symbols.NoObj)
  elsif k = Ast.NCharLit then
    result := Types.TChar; Sem.Set(c.sem, n, result, Symbols.NoObj);
    Sem.SetConst(c.sem, n, Ast.Val(c.tree, n))
  elsif k = Ast.NStringLit then result := StringLit(c, n)
  else
    result := Types.TNil; Sem.Set(c.sem, n, result, Symbols.NoObj)
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Literal;

(*@ purpose: Проверить операнд n: выражение, имя типа или имя модуля; тип 0 при ошибке или у модуля.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: для a + 1 с a типа integer результат Types.TInt
*)
procedure ^ Operand*(c: CheckCtx.Ctx; n: integer): integer;

(*@ purpose: Проверить выражение n как значение (не тип, не модуль, не встроенная); тип 0 при ошибке.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: для a + 1 с a типа integer результат Types.TInt
*)
procedure Expr*(c: CheckCtx.Ctx; n: integer): integer;
  var result, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Operand(c, n);
  o := Sem.ObjOf(c.sem, n);
  if o # Symbols.NoObj then
    if KindIs(c, o, Symbols.OModule, Symbols.OModule)
        or KindIs(c, o, Symbols.OBuiltin, Symbols.OBuiltin) then
      CheckCtx.Fail(c, n, "value expected"); result := Types.NoType
    elsif KindIs(c, o, Symbols.OType, Symbols.OType) then
      CheckCtx.Fail(c, n, "type name used as a value"); result := Types.NoType
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Expr;

(*@ purpose: Тип члена модуля с именем id (выбор M.x); объект записывается в Sem.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (mobj >= 1) & (mobj < Symbols.ObjCount(c.syms))
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: Out.Ln -- процедура модуля Out
*)
procedure Member(c: CheckCtx.Ctx; n, mobj, id: integer): integer;
  var result, m: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (mobj >= 1) & (mobj < Symbols.ObjCount(c.syms)), 21);
  result := Types.NoType; m := Symbols.NoObj;
  if (id >= 0) & (Symbols.Get(c.syms, mobj, Symbols.FAux) > 0) then
    m := Symbols.Find(c.syms, short(Symbols.Get(c.syms, mobj, Symbols.FAux)), id)
  end;
  if (m = Symbols.NoObj) or (Symbols.Get(c.syms, m, Symbols.FFlags) mod 2 # Symbols.Exported) then
    CheckCtx.Fail(c, n, "name is not exported by the module")
  else
    result := UseObj(c, n, m)
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Member;

(*@ purpose: Тип поля с именем id у записи (или записи, на которую указывает указатель) bt.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (bt >= 1) & (bt < Types.Count(c.types))
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: для p.x с p: pointer to record x: integer -- integer
*)
procedure Field(c: CheckCtx.Ctx; n, bt, id: integer): integer;
  var result, rt, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (bt >= 1) & (bt < Types.Count(c.types)), 21);
  result := Types.NoType; rt := bt;
  if Types.Kind(c.types, rt) = Types.KPointer then rt := Types.Base(c.types, rt) end;
  if Types.Kind(c.types, rt) # Types.KRecord then CheckCtx.Fail(c, n, "record expected")
  else
    k := Types.FindMember(c.types, rt, id);
    if (id < 0) or (k < 0) then CheckCtx.Fail(c, n, "no such field")
    else
      result := Types.MemberType(c.types, rt, k);
      Sem.Set(c.sem, n, result, Symbols.NoObj)
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Field;

(*@ purpose: Проверить выбор n: поле записи или член модуля.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NSelect)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: r.x и Out.Ln
*)
procedure Select(c: CheckCtx.Ctx; n: integer): integer;
  var result, base, bt, bo, id: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NSelect), 21);
  result := Types.NoType;
  base := Ast.Child(c.tree, n, 0);
  id := CheckCtx.NameId(c, n);
  bt := Operand(c, base);
  bo := Sem.ObjOf(c.sem, base);
  if (bo # Symbols.NoObj) & KindIs(c, bo, Symbols.OModule, Symbols.OModule) then
    result := Member(c, n, bo, id)
  elsif bt # Types.NoType then
    if (bo # Symbols.NoObj) & KindIs(c, bo, Symbols.OType, Symbols.OType) then
      CheckCtx.Fail(c, n, "selector applied to a type")
    else
      result := Field(c, n, bt, id)
    end
  elsif bo # Symbols.NoObj then CheckCtx.Fail(c, n, "invalid selector")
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
  elsif ~TypeRel.IsInteger(c.types, it) then CheckCtx.Fail(c, idx, "integer index expected")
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
  if result # Types.NoType then Sem.Set(c.sem, n, result, Symbols.NoObj) end;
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
      Sem.Set(c.sem, n, result, Symbols.NoObj)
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
  var result, a, ta, op: integer; v: longint;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NUnary), 21);
  result := Types.NoType;
  a := Ast.Child(c.tree, n, 0);
  ta := Expr(c, a);
  op := short(Ast.Val(c.tree, n)); v := 0;
  if ta # Types.NoType then
    result := CheckOps.UnaryType(c.types, op, ta);
    if result = Types.NoType then CheckCtx.Fail(c, n, "operand of wrong type")
    else
      Sem.Set(c.sem, n, result, Symbols.NoObj);
      if Sem.IsConst(c.sem, a) & CheckOps.FoldUnary(op, Types.Kind(c.types, ta) = Types.TSet,
          Sem.Value(c.sem, a), v) & CheckOps.Fits(c.types, result, v) then
        Sem.SetConst(c.sem, n, v)
      end
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Unary;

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
    result := CheckOps.BinaryType(c.types, short(Ast.Val(c.tree, n)), ta, tb);
    if result = Types.NoType then CheckCtx.Fail(c, n, "operands of wrong type")
    else
      Sem.Set(c.sem, n, result, Symbols.NoObj);
      if Sem.IsConst(c.sem, a) & Sem.IsConst(c.sem, b) then FoldBinary(c, n, a, b, ta, result) end
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Binary;

(*@ purpose: Добавить в маску mask биты lo..hi; ложь, если границы вне 0..31.
    pre 20: (mask >= 0) & (mask <= 4294967295)
    modifies: mask
    example: AddBits(m, 1, 3) добавляет биты 1, 2, 3
*)
procedure AddBits(var mask: longint; lo, hi: longint): boolean;
  var result: boolean; i, p, m: longint;
begin
  assert((mask >= 0) & (mask <= 4294967295), 20);
  result := (lo >= 0) & (hi <= 31);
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
  if (t # Types.NoType) & ~TypeRel.IsInteger(c.types, t) then
    CheckCtx.Fail(c, lo, "integer expected"); ok := false
  end;
  if hi # Ast.NoNode then
    t := Expr(c, hi);
    if (t # Types.NoType) & ~TypeRel.IsInteger(c.types, t) then
      CheckCtx.Fail(c, hi, "integer expected"); ok := false
    end
  else hi := lo
  end;
  if ok & Sem.IsConst(c.sem, lo) & Sem.IsConst(c.sem, hi) then
    if ~AddBits(mask, Sem.Value(c.sem, lo), Sem.Value(c.sem, hi)) then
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
  Sem.Set(c.sem, n, result, Symbols.NoObj);
  if ok then Sem.SetConst(c.sem, n, mask) end;
  assert(result = Types.TSet, 60);
  return result
end SetExpr;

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
procedure Args(c: CheckCtx.Ctx; n, ct: integer);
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

(*@ purpose: Проверить вызов n (NCall или NCallStmt): тип значения, NoResult для процедуры,
      0 при ошибке.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (Ast.Kind(c.tree, n) = Ast.NCall) or (Ast.Kind(c.tree, n) = Ast.NCallStmt)
    variant: n
    post 60: (result >= NoResult) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: Call для inc(i) даёт NoResult, для len(a) -- integer
*)
procedure Call*(c: CheckCtx.Ctx; n: integer): integer;
  var result, callee, ct, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((Ast.Kind(c.tree, n) = Ast.NCall) or (Ast.Kind(c.tree, n) = Ast.NCallStmt), 22);
  result := Types.NoType;
  callee := Ast.Child(c.tree, n, 0);
  ct := Operand(c, callee);
  o := Sem.ObjOf(c.sem, callee);
  if (o # Symbols.NoObj) & KindIs(c, o, Symbols.OBuiltin, Symbols.OBuiltin) then
    CheckArgs(c, n, true);
    result := CheckBuiltin.Check(c, n, short(Symbols.Get(c.syms, o, Symbols.FAux)))
  elsif ct # Types.NoType then
    CheckArgs(c, n, false);
    if Types.Kind(c.types, ct) # Types.KProc then CheckCtx.Fail(c, n, "procedure expected")
    else
      Args(c, n, ct);
      result := Types.Base(c.types, ct);
      if result = Types.NoType then result := NoResult end;
      if (Ast.Kind(c.tree, n) = Ast.NCall) & (result # NoResult) then Sem.Set(c.sem, n, result, Symbols.NoObj) end
    end
  elsif o # Symbols.NoObj then CheckCtx.Fail(c, n, "procedure expected")
  end;
  assert((result >= NoResult) & (result < Types.Count(c.types)), 60);
  return result
end Call;

procedure Operand*(c: CheckCtx.Ctx; n: integer): integer;
  var result, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  k := Ast.Kind(c.tree, n);
  if (k >= Ast.NIntLit) & (k <= Ast.NNil) then result := Literal(c, n)
  elsif k = Ast.NIdent then result := Ident(c, n)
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
