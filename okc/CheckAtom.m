(*@ module: CheckAtom
    kind: lib
    purpose: Нерекурсивные части проверки выражений: имена, литералы, члены модулей, поля записей.
    note: Результат -- номер типа, 0 при ошибке (о ней уже сообщено). Результаты узлов
      записываются в c.sem. Всё, что требует проверки подвыражений, остаётся в CheckExpr.
*)
module CheckAtom;

import Ast, CheckCtx, CheckOps, Sem, Symbols, TypeRel, Types;

const
  NameBuf = 256;
  Pending* = 1;   (* Aux объекта-типа: описание ещё не разрешено *)

(*@ purpose: Объект o имеет вид из диапазона [lo, hi].
    pre 20: c # nil
    pre 21: (o >= 1) & (o < Symbols.ObjCount(c.syms))
    modifies: -
    example: KindIs(c, o, Symbols.OVar, Symbols.OVarParam)
*)
procedure KindIs*(c: CheckCtx.Ctx; o, lo, hi: integer): boolean;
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
procedure Ident*(c: CheckCtx.Ctx; n: integer): integer;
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

(*@ purpose: Проверить управляющую переменную цикла for n: имя объявлено и называет переменную
      или параметр целого типа; результат -- её тип или 0 (с сообщением об ошибке).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NFor)
    post 60: (result = Types.NoType) or TypeRel.IsInteger(c.types, result)
    modifies: c.diag^, c.names^, c.sem^
    example: для for i := 0 to 9 с i типа integer результат Types.TInt
*)
procedure ForVar*(c: CheckCtx.Ctx; n: integer): integer;
  var result, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NFor), 21);
  result := Types.NoType;
  o := Declared(c, n);
  if o = Symbols.NoObj then (* ошибка уже сообщена *)
  elsif KindIs(c, o, Symbols.OVar, Symbols.OVarParam) then
    result := UseObj(c, n, o);
    if (result # Types.NoType) & ~TypeRel.IsInteger(c.types, result) then
      CheckCtx.Fail(c, n, "integer variable expected"); result := Types.NoType
    end
  else CheckCtx.Fail(c, n, "integer variable expected")
  end;
  assert((result = Types.NoType) or TypeRel.IsInteger(c.types, result), 60);
  return result
end ForVar;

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
    Sem.SetType(c.sem, n, result);
    Ast.GetString(c.tree, Ast.Str(c.tree, n), s);
    if k = 1 then Sem.SetConst(c.sem, n, ord(s[0])) end
  else CheckCtx.Fail(c, n, "too many types")
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end StringLit;

(*@ purpose: Тип вещественного литерала n: longreal при порядке с буквой D, иначе real.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NRealLit)
    post 60: (result = Types.TReal) or (result = Types.TLongReal)
    modifies: -
    example: 1.0D0 -- longreal, 1.5E3 -- real
*)
procedure RealType(c: CheckCtx.Ctx; n: integer): integer;
  var result, i: integer; s: array 64 of char;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NRealLit), 21);
  result := Types.TReal;
  if Ast.StringLength(c.tree, Ast.Str(c.tree, n)) < len(s) then
    Ast.GetString(c.tree, Ast.Str(c.tree, n), s); i := 0;
    (*@ invariant -: в s[0..i) нет буквы D
        variant: len(s) - i
    *)
    while (i < len(s)) & (s[i] # 0X) & (s[i] # "D") do inc(i) end;
    if (i < len(s)) & (s[i] = "D") then result := Types.TLongReal end
  end;
  assert((result = Types.TReal) or (result = Types.TLongReal), 60);
  return result
end RealType;

(*@ purpose: Проверить литерал n (число, вещественное, знак, строка, nil).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (Ast.Kind(c.tree, n) >= Ast.NIntLit) & (Ast.Kind(c.tree, n) <= Ast.NNil)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.types^, c.sem^
    example: литерал 5 -- integer со значением 5
*)
procedure Literal*(c: CheckCtx.Ctx; n: integer): integer;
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
    Sem.SetType(c.sem, n, result);
    Sem.SetConst(c.sem, n, Ast.Val(c.tree, n))
  elsif k = Ast.NRealLit then
    result := RealType(c, n); Sem.SetType(c.sem, n, result)
  elsif k = Ast.NCharLit then
    result := Types.TChar; Sem.SetType(c.sem, n, result);
    Sem.SetConst(c.sem, n, Ast.Val(c.tree, n))
  elsif k = Ast.NStringLit then result := StringLit(c, n)
  else
    result := Types.TNil; Sem.SetType(c.sem, n, result)
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Literal;

(*@ purpose: Тип члена модуля с именем id (выбор M.x); объект записывается в Sem.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (mobj >= 1) & (mobj < Symbols.ObjCount(c.syms))
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: Out.Ln -- процедура модуля Out
*)
procedure Member*(c: CheckCtx.Ctx; n, mobj, id: integer): integer;
  var result, m: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (mobj >= 1) & (mobj < Symbols.ObjCount(c.syms)), 21);
  result := Types.NoType; m := Symbols.NoObj;
  if (id >= 0) & (Symbols.Get(c.syms, mobj, Symbols.FAux) > 0) then
    m := Symbols.Find(c.syms, short(Symbols.Get(c.syms, mobj, Symbols.FAux)), id)
  end;
  if Symbols.Get(c.syms, mobj, Symbols.FAux) <= 0 then (* модуль неизвестен: ошибка сообщена *)
  elsif (m = Symbols.NoObj) or (Symbols.Get(c.syms, m, Symbols.FFlags) mod 2 # Symbols.Exported)
  then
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
    example: для p.x с p: pointer to record x: integer -- integer; неэкспортированное поле записи
      другого модуля (её тип создан до c.firstType) -- ошибка
*)
procedure Field*(c: CheckCtx.Ctx; n, bt, id: integer): integer;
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
    elsif (rt < c.firstType) & (Types.MemberFlag(c.types, rt, k) # 1) then
      CheckCtx.Fail(c, n, "field is not exported")
    else
      result := Types.MemberType(c.types, rt, k);
      Sem.SetType(c.sem, n, result)
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Field;


(*@ purpose: Объект узла n существует и имеет вид из диапазона [lo, hi].
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: -
    example: ObjIs(c, n, Symbols.OType, Symbols.OType) -- n называет тип
*)
procedure ObjIs(c: CheckCtx.Ctx; n, lo, hi: integer): boolean;
  var result: boolean; o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  o := Sem.ObjOf(c.sem, n);
  result := (o # Symbols.NoObj) & KindIs(c, o, lo, hi);
  return result
end ObjIs;

(*@ purpose: Тип t -- целочисленный.
    pre 20: c # nil
    pre 21: (t >= 0) & (t < Types.Count(c.types))
    modifies: -
    example: IsIntegral(c, Types.TLong)
*)
procedure IsIntegral*(c: CheckCtx.Ctx; t: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert((t >= 0) & (t < Types.Count(c.types)), 21);
  result := (t # Types.NoType) & TypeRel.IsInteger(c.types, t);
  return result
end IsIntegral;

(*@ purpose: Узел n называет модуль или встроенную (не значение).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: -
    example: для имени Out результат истина
*)
procedure IsNonValue*(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := ObjIs(c, n, Symbols.OModule, Symbols.OBuiltin);
  return result
end IsNonValue;

(*@ purpose: Узел n называет тип.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: -
    example: для имени integer результат истина
*)
procedure IsTypeName*(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := ObjIs(c, n, Symbols.OType, Symbols.OType);
  return result
end IsTypeName;

(*@ purpose: Узел n называет модуль.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: -
    example: для имени Out результат истина
*)
procedure IsModuleName*(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := ObjIs(c, n, Symbols.OModule, Symbols.OModule);
  return result
end IsModuleName;

(*@ purpose: Разрешить имя типа n (простое или M.T): тип или 0 с ошибкой; имя типа, описание
      которого ещё не разрешено (Aux = Pending), -- ошибка использования до описания.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NIdent)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.sem^
    example: для integer -- Types.TInt
*)
procedure TypeName*(c: CheckCtx.Ctx; n: integer): integer;
  var result, q: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NIdent), 21);
  result := Types.NoType;
  q := Ast.Child(c.tree, n, 0);
  if q = Ast.NoNode then result := Ident(c, n)
  else
    result := Ident(c, q);
    if IsModuleName(c, q) then
      result := Member(c, n, Sem.ObjOf(c.sem, q), CheckCtx.NameId(c, n))
    else
      if (result # Types.NoType) or (Sem.ObjOf(c.sem, q) # 0) then
        CheckCtx.Fail(c, q, "module name expected")
      end;
      result := Types.NoType
    end
  end;
  if IsNonValue(c, n) or (result # Types.NoType) & ~IsTypeName(c, n) then
    CheckCtx.Fail(c, n, "type name expected"); result := Types.NoType
  elsif (result = Types.NoType) & IsTypeName(c, n) then
    if Symbols.Get(c.syms, Sem.ObjOf(c.sem, n), Symbols.FAux) = Pending then
      CheckCtx.Fail(c, n, "type is used before its declaration")
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end TypeName;

end CheckAtom.
