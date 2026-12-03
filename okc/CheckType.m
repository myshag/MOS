(*@ module: CheckType
    kind: lib
    purpose: Разрешение узлов типов Оберона-К в типы пула Types и проверка их ограничений.
    note: Resolve возвращает номер типа, 0 при ошибке (о ней уже сообщено). Тип записи и тип
      указателя допустимы только непосредственно в описании типа (параметр direct), как требует
      L-13. Длины массивов -- константные целые выражения. Открытый массив отвергается как
      элемент массива и поле записи; запрет открытого массива у переменных и в описаниях типов
      (кроме основы указателя) проверяет вызывающий. Узел типа, общий для группы имён,
      разрешается один раз (отметка Sem.Done): повторный Resolve возвращает тот же результат,
      в том числе 0, без новых сообщений. Signature строит процедурный тип по списку параметров и
      типу результата -- для NProcType и для заголовков процедур.
*)
module CheckType;

import Ast, CheckAtom, CheckCtx, CheckExpr, Sem, Symbols, Types;

const
  Pending* = 1;          (* Aux объекта-типа: описание ещё не разрешено *)
  MaxDims = 8;           (* наибольшее число длин в одном массиве *)
  MaxLength = 2147483647;

(*@ purpose: Разрешить узел типа n; direct -- узел стоит прямо в описании типа.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: для "array 10 of integer" -- массив из 10 integer
*)
procedure ^ Resolve*(c: CheckCtx.Ctx; n: integer; direct: boolean): integer;

(*@ purpose: Разрешить имя типа n (простое или M.T): тип или 0 с ошибкой; имя типа, описание
      которого ещё не разрешено (Aux = Pending), -- ошибка использования до описания.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NIdent)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.sem^
    example: для integer -- Types.TInt
*)
procedure Named(c: CheckCtx.Ctx; n: integer): integer;
  var result, q: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NIdent), 21);
  result := Types.NoType;
  q := Ast.Child(c.tree, n, 0);
  if q = Ast.NoNode then result := CheckAtom.Ident(c, n)
  else
    result := CheckAtom.Ident(c, q);
    if CheckAtom.IsModuleName(c, q) then
      result := CheckAtom.Member(c, n, Sem.ObjOf(c.sem, q), CheckCtx.NameId(c, n))
    else
      if (result # Types.NoType) or (Sem.ObjOf(c.sem, q) # 0) then
        CheckCtx.Fail(c, q, "module name expected")
      end;
      result := Types.NoType
    end
  end;
  if CheckAtom.IsNonValue(c, n) or (result # Types.NoType) & ~CheckAtom.IsTypeName(c, n) then
    CheckCtx.Fail(c, n, "type name expected"); result := Types.NoType
  elsif (result = Types.NoType) & CheckAtom.IsTypeName(c, n) then
    if Symbols.Get(c.syms, Sem.ObjOf(c.sem, n), Symbols.FAux) = Pending then
      CheckCtx.Fail(c, n, "type is used before its declaration")
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Named;

(*@ purpose: Длина массива из константного выражения e: значение или -1 с ошибкой.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, e)
    post 60: result >= -1
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: для "10" -- 10; для "0" -- ошибка
*)
procedure Length(c: CheckCtx.Ctx; e: integer): integer;
  var result, t: integer; v: longint;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, e), 21);
  result := -1;
  t := CheckExpr.Expr(c, e);
  if t = Types.NoType then (* ошибка уже сообщена *)
  elsif ~CheckAtom.IsIntegral(c, t) or ~Sem.IsConst(c.sem, e) then
    CheckCtx.Fail(c, e, "constant integer expected")
  else
    v := Sem.Value(c.sem, e);
    if (v < 1) or (v > MaxLength) then CheckCtx.Fail(c, e, "invalid array length")
    else result := short(v)
    end
  end;
  assert(result >= -1, 60);
  return result
end Length;

(*@ purpose: t -- номер типа вида запись.
    pre 20: c # nil
    modifies: -
    example: IsRecord(c, Types.TInt) -- ложь
*)
procedure IsRecord(c: CheckCtx.Ctx; t: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  result := (t >= 1) & (t < Types.Count(c.types)) & (Types.Kind(c.types, t) = Types.KRecord);
  return result
end IsRecord;

(*@ purpose: Тип элемента ty годится как элемент массива или поле: не открытый массив.
    pre 20: c # nil
    pre 21: (ty >= 1) & (ty < Types.Count(c.types))
    modifies: -
    example: Storable(c, массив-открытый) -- ложь
*)
procedure Storable(c: CheckCtx.Ctx; ty: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert((ty >= 1) & (ty < Types.Count(c.types)), 21);
  result := ~((Types.Kind(c.types, ty) = Types.KArray) & (Types.Len(c.types, ty) = Types.Open));
  return result
end Storable;

(*@ purpose: Обернуть элемент elem массивами по длинам lens[0..count): первая длина внешняя;
      count = 0 -- открытый массив; отрицательная длина или полный пул типов (ошибка у узла n)
      дают 0.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (elem >= 1) & (elem < Types.Count(c.types))
    pre 22: (count >= 0) & (count <= len(lens))
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.types^
    example: elem = char, lens = (2, 3) -- array 2 of array 3 of char
*)
procedure WrapDims(c: CheckCtx.Ctx; n, elem: integer; lens: array of integer;
    count: integer): integer;
  var result, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (elem >= 1) & (elem < Types.Count(c.types)), 21);
  assert((count >= 0) & (count <= len(lens)), 22);
  result := elem; k := count - 1;
  if ~Types.CanMake(c.types, 0) then
    CheckCtx.Fail(c, n, "too many types"); result := Types.NoType
  elsif count = 0 then result := Types.Make(c.types, Types.KArray, elem, Types.Open)
  end;
  (*@ invariant -: result -- массив по длинам k+1..count-1, 0 после ошибки
      variant: k + 1
  *)
  while (k >= 0) & (result # Types.NoType) do
    if lens[k] < 0 then result := Types.NoType
    elsif ~Types.CanMake(c.types, 0) then
      CheckCtx.Fail(c, n, "too many types"); result := Types.NoType
    else result := Types.Make(c.types, Types.KArray, result, lens[k])
    end;
    dec(k)
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end WrapDims;

(*@ purpose: Разрешить массив n: элемент, затем длины от последней к первой.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NArrayType)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: "array 3, 4 of char" -- array 3 of array 4 of char
*)
procedure ArrayType(c: CheckCtx.Ctx; n: integer): integer;
  var result, e, count: integer; lens: array MaxDims of integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NArrayType), 21);
  result := Resolve(c, Ast.Child(c.tree, n, 1), false);
  e := Ast.Child(c.tree, n, 0); count := 0;
  (*@ invariant -: в lens первые count длин списка до e; 0 после ошибки
      variant: Ast.Count(c.tree) - e
  *)
  while (e # Ast.NoNode) & (count < MaxDims) do
    lens[count] := Length(c, e); inc(count);
    e := Ast.Next(c.tree, e)
  end;
  if e # Ast.NoNode then
    CheckCtx.Fail(c, n, "too many array dimensions"); result := Types.NoType
  end;
  if (result # Types.NoType) & (count > 0) & ~Storable(c, result) then
    CheckCtx.Fail(c, n, "open array as an element"); result := Types.NoType
  end;
  if result # Types.NoType then result := WrapDims(c, n, result, lens, count) end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end ArrayType;

(*@ purpose: Дописать в запись rec поле из узла f (имя, тип, экспорт); ошибка при повторе имени.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, f) & (Ast.Kind(c.tree, f) = Ast.NField)
    pre 22: IsRecord(c, rec)
    variant: f
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: поле x: integer
*)
procedure AddField(c: CheckCtx.Ctx; rec, f: integer);
  var id, ty: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, f) & (Ast.Kind(c.tree, f) = Ast.NField), 21);
  assert(IsRecord(c, rec), 22);
  id := CheckCtx.NameId(c, f);
  ty := Resolve(c, Ast.Child(c.tree, f, 0), false);
  if id < 0 then CheckCtx.Fail(c, f, "invalid field name")
  elsif Types.FindMember(c.types, rec, id) >= 0 then CheckCtx.Fail(c, f, "duplicate field")
  elsif ty = Types.NoType then (* ошибка уже сообщена *)
  elsif ~Storable(c, ty) then CheckCtx.Fail(c, f, "open array as a field")
  elsif ~Types.CanMake(c.types, 1) then CheckCtx.Fail(c, f, "too many members")
  else Types.AddMember(c.types, rec, id, ty, short(Ast.Val(c.tree, f)))
  end
end AddField;

(*@ purpose: Заполнить пустую запись rec полями из узла n (NRecordType).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NRecordType)
    pre 22: IsRecord(c, rec)
    variant: n
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: "record x, y: integer end" добавляет поля x и y
*)
procedure FillRecord*(c: CheckCtx.Ctx; rec, n: integer);
  var f: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NRecordType), 21);
  assert(IsRecord(c, rec), 22);
  f := Ast.Child(c.tree, n, 0);
  (*@ invariant -: поля списка до f добавлены в rec
      variant: Ast.Count(c.tree) - f
  *)
  while f # Ast.NoNode do
    AddField(c, rec, f);
    f := Ast.Next(c.tree, f)
  end
end FillRecord;

(*@ purpose: Дописать в процедурный тип pt параметр из узла p; ошибка при повторе имени или
      полном пуле членов. Параметр с ошибочным типом получает тип integer, чтобы число
      параметров сохранилось.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NParam)
    pre 22: (pt >= 1) & (pt < Types.Count(c.types)) & (Types.Kind(c.types, pt) = Types.KProc)
    variant: p
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: параметр var b: char
*)
procedure AddParam(c: CheckCtx.Ctx; pt, p: integer);
  var id, ty: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NParam), 21);
  assert((pt >= 1) & (pt < Types.Count(c.types)) & (Types.Kind(c.types, pt) = Types.KProc), 22);
  id := CheckCtx.NameId(c, p);
  ty := Resolve(c, Ast.Child(c.tree, p, 0), false);
  if ty = Types.NoType then ty := Types.TInt end;
  if id < 0 then CheckCtx.Fail(c, p, "invalid parameter name")
  elsif Types.FindMember(c.types, pt, id) >= 0 then CheckCtx.Fail(c, p, "duplicate parameter")
  elsif ~Types.CanMake(c.types, 1) then CheckCtx.Fail(c, p, "too many members")
  else Types.AddMember(c.types, pt, id, ty, short(Ast.Val(c.tree, p)))
  end
end AddParam;

(*@ purpose: Построить процедурный тип по списку параметров params и узлу результата res
      (NoNode -- нет результата).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & ((params = Ast.NoNode) or Ast.IsNode(c.tree, params))
    pre 22: (res = Ast.NoNode) or Ast.IsNode(c.tree, res)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: "(a: integer; var b: char): boolean"
*)
procedure Signature*(c: CheckCtx.Ctx; n, params, res: integer): integer;
  var result, rt, p: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & ((params = Ast.NoNode) or Ast.IsNode(c.tree, params)), 21);
  assert((res = Ast.NoNode) or Ast.IsNode(c.tree, res), 22);
  rt := Types.NoType;
  if res # Ast.NoNode then
    rt := Resolve(c, res, false);
    if (rt # Types.NoType) & ((Types.Kind(c.types, rt) = Types.KArray)
        or (Types.Kind(c.types, rt) = Types.KRecord)) then
      CheckCtx.Fail(c, res, "result must be a basic or pointer type"); rt := Types.NoType
    end
  end;
  result := Types.NoType;
  if Types.CanMake(c.types, 0) then result := Types.Make(c.types, Types.KProc, rt, 0)
  else CheckCtx.Fail(c, n, "too many types")
  end;
  p := params;
  (*@ invariant -: параметры до p добавлены в result
      variant: Ast.Count(c.tree) - p
  *)
  while (p # Ast.NoNode) & (result # Types.NoType) do
    AddParam(c, result, p);
    p := Ast.Next(c.tree, p)
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Signature;

(*@ purpose: Разрешить указатель n (линейный, если у узла val = 1): основа -- запись или массив.
      Переносимость основы проверяет CheckTypeDecl, когда записи заполнены.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NPointerType)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: "pointer to TDesc" с TDesc -- запись
*)
procedure PointerType(c: CheckCtx.Ctx; n: integer): integer;
  var result, base: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NPointerType), 21);
  result := Types.NoType;
  base := Resolve(c, Ast.Child(c.tree, n, 0), false);
  if base = Types.NoType then (* ошибка уже сообщена *)
  elsif (Types.Kind(c.types, base) # Types.KRecord)
      & (Types.Kind(c.types, base) # Types.KArray) then
    CheckCtx.Fail(c, n, "pointer base must be a record or an array")
  elsif ~Types.CanMake(c.types, 0) then CheckCtx.Fail(c, n, "too many types")
  elsif Ast.Val(c.tree, n) = 1 then
    result := Types.Make(c.types, Types.KPointer, base, Types.Linear)
  else result := Types.Make(c.types, Types.KPointer, base, 0)
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end PointerType;

(*@ purpose: Разрешить запись n (создать новый тип и заполнить поля).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NRecordType)
    variant: n
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: "record x: integer end"
*)
procedure RecordType(c: CheckCtx.Ctx; n: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NRecordType), 21);
  result := Types.NoType;
  if Types.CanMake(c.types, 0) then
    result := Types.Make(c.types, Types.KRecord, Types.NoType, 0);
    FillRecord(c, result, n)
  else CheckCtx.Fail(c, n, "too many types")
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end RecordType;

procedure Resolve*(c: CheckCtx.Ctx; n: integer; direct: boolean): integer;
  var result, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  k := Ast.Kind(c.tree, n);
  result := Types.NoType;
  if Sem.Done(c.sem, n) then result := Sem.TypeOf(c.sem, n) (* уже разрешён, возможно с ошибкой *)
  elsif k = Ast.NIdent then result := Named(c, n)
  elsif k = Ast.NArrayType then result := ArrayType(c, n)
  elsif k = Ast.NProcType then
    result := Signature(c, n, Ast.Child(c.tree, n, 0), Ast.Child(c.tree, n, 1))
  elsif ~direct & ((k = Ast.NRecordType) or (k = Ast.NPointerType)) then
    CheckCtx.Fail(c, n, "record and pointer types must be named")
  elsif k = Ast.NRecordType then result := RecordType(c, n)
  elsif k = Ast.NPointerType then result := PointerType(c, n)
  elsif (k = Ast.NContractType) or (k = Ast.NEndpointType) then
    CheckCtx.Fail(c, n, "tasks and channels are not implemented yet")
  else CheckCtx.Fail(c, n, "type expected")
  end;
  if ~Sem.Done(c.sem, n) then
    if (result = Types.NoType) or (k # Ast.NIdent) then Sem.SetType(c.sem, n, result) end;
    Sem.MarkDone(c.sem, n)
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Resolve;

end CheckType.
