(*@ module: CheckTypeDecl
    kind: lib
    purpose: Проверка раздела описаний типов в три прохода, допускающих ссылку вперёд через
      указатель (T = pointer to TDesc; TDesc = record next: T end).
    note: Проход 1 объявляет все имена: запись сразу получает пустой тип, остальные -- отметку
      CheckType.Pending. Проход 2 разрешает указатели (их основа -- уже созданная запись или
      массив). Проход 3 по порядку заполняет записи и разрешает остальные описания; имя с
      отметкой Pending здесь -- использование до описания. Проход 4: запись, содержащая себя по
      значению (прямо, через массив или вложенную запись, до глубины MaxDepth), -- ошибка;
      основа указателя проверяется на переносимость (X-1 .. X-3).
*)
module CheckTypeDecl;

import Ast, CheckCtx, CheckType, Sem, Symbols, TypeRel, Types;

const
  MaxDepth = 16;   (* глубина поиска записи внутри самой себя *)

(*@ purpose: Значение типа t содержит запись rec по значению (сама rec, элемент массива, поле
      вложенной записи) не глубже depth уровней.
    pre 20: c # nil
    pre 21: (rec >= 1) & (rec < Types.Count(c.types)) & (t >= 1) & (t < Types.Count(c.types))
    pre 22: depth >= 0
    variant: depth
    modifies: -
    example: для R = record a: array 2 of R end тип поля a содержит R
*)
procedure Embeds(c: CheckCtx.Ctx; rec, t, depth: integer): boolean;
  var result: boolean; i: integer;
begin
  assert(c # nil, 20);
  assert((rec >= 1) & (rec < Types.Count(c.types)) & (t >= 1) & (t < Types.Count(c.types)), 21);
  assert(depth >= 0, 22);
  result := t = rec;
  if result or (depth = 0) then (* найдено или глубина исчерпана *)
  elsif Types.Kind(c.types, t) = Types.KArray then
    result := Embeds(c, rec, Types.Base(c.types, t), depth - 1)
  elsif Types.Kind(c.types, t) = Types.KRecord then
    i := 0;
    (*@ invariant -: поля 0..i-1 не содержат rec
        variant: Types.MemberCount(c.types, t) - i
    *)
    while ~result & (i < Types.MemberCount(c.types, t)) do
      result := Embeds(c, rec, Types.MemberType(c.types, t, i), depth - 1); inc(i)
    end
  end;
  return result
end Embeds;

(*@ purpose: Проход 1 для описания d: объявить имя; запись -- с новым пустым типом, остальное --
      с отметкой Pending.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, d) & (Ast.Kind(c.tree, d) = Ast.NTypeDecl)
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^
    example: TDesc = record ... end получает пустую запись
*)
procedure Announce(c: CheckCtx.Ctx; d: integer);
  var tn, t, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, d) & (Ast.Kind(c.tree, d) = Ast.NTypeDecl), 21);
  tn := Ast.Child(c.tree, d, 0);
  t := Types.NoType;
  if Ast.Kind(c.tree, tn) # Ast.NRecordType then (* тип -- в проходах 2 и 3 *)
  elsif Types.CanMake(c.types, 0) then
    t := Types.Make(c.types, Types.KRecord, Types.NoType, 0);
    Sem.SetType(c.sem, tn, t); Sem.MarkDone(c.sem, tn)
  else CheckCtx.Fail(c, tn, "too many types")
  end;
  o := CheckCtx.Declare(c, d, Symbols.OType, t, Ast.Val(c.tree, d) = 1);
  if (o # Symbols.NoObj) & (t = Types.NoType) then
    Symbols.Set(c.syms, o, Symbols.FAux, CheckType.Pending)
  end
end Announce;

(*@ purpose: Разрешить тип описания d (проход 2 -- указатели, 3 -- остальное) и записать его
      в объект; открытый массив вне основы указателя -- ошибка.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, d) & (Ast.Kind(c.tree, d) = Ast.NTypeDecl)
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^
    example: T = pointer to TDesc получает указатель на запись TDesc
*)
procedure Complete(c: CheckCtx.Ctx; d: integer);
  var tn, t, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, d) & (Ast.Kind(c.tree, d) = Ast.NTypeDecl), 21);
  tn := Ast.Child(c.tree, d, 0);
  o := Sem.ObjOf(c.sem, d);
  t := Sem.TypeOf(c.sem, tn);
  if Ast.Kind(c.tree, tn) # Ast.NRecordType then t := CheckType.Resolve(c, tn, true)
  elsif t # Types.NoType then CheckType.FillRecord(c, t, tn)
  end;
  if (t # Types.NoType) & (Types.Kind(c.types, t) = Types.KArray)
      & (Types.Len(c.types, t) = Types.Open) then
    CheckCtx.Fail(c, tn, "open array in a type declaration"); t := Types.NoType
  end;
  if o # Symbols.NoObj then
    Symbols.Set(c.syms, o, Symbols.FType, t); Symbols.Set(c.syms, o, Symbols.FAux, 0);
    Sem.Set(c.sem, d, t, o)
  end
end Complete;

(*@ purpose: Запись rec содержит себя по значению через одно из своих полей.
    pre 20: c # nil
    pre 21: (rec >= 1) & (rec < Types.Count(c.types))
    pre 22: Types.Kind(c.types, rec) = Types.KRecord
    modifies: -
    example: R = record x: R end содержит себя
*)
procedure SelfContained(c: CheckCtx.Ctx; rec: integer): boolean;
  var result: boolean; i: integer;
begin
  assert(c # nil, 20);
  assert((rec >= 1) & (rec < Types.Count(c.types)), 21);
  assert(Types.Kind(c.types, rec) = Types.KRecord, 22);
  result := false; i := 0;
  (*@ invariant -: поля 0..i-1 не содержат rec
      variant: Types.MemberCount(c.types, rec) - i
  *)
  while ~result & (i < Types.MemberCount(c.types, rec)) do
    result := Embeds(c, rec, Types.MemberType(c.types, rec, i), MaxDepth); inc(i)
  end;
  return result
end SelfContained;

(*@ purpose: Основа указателя ptr допустима: у линейного -- переносимая (X-1, X-2), у обычного --
      не линейная (X-3).
    pre 20: c # nil
    pre 21: (ptr >= 1) & (ptr < Types.Count(c.types))
    pre 22: Types.Kind(c.types, ptr) = Types.KPointer
    modifies: c.diag^
    example: для pointer to record l: Line end -- ошибка
*)
procedure PointerBase(c: CheckCtx.Ctx; d, ptr: integer);
  var base: integer;
begin
  assert(c # nil, 20);
  assert((ptr >= 1) & (ptr < Types.Count(c.types)), 21);
  assert(Types.Kind(c.types, ptr) = Types.KPointer, 22);
  base := Types.Base(c.types, ptr);
  if TypeRel.IsLinearPtr(c.types, ptr) then
    if ~TypeRel.Transferable(c.types, base) then
      CheckCtx.Fail(c, d, "linear pointer base must be transferable")
    end
  elsif TypeRel.IsLinear(c.types, base) then
    CheckCtx.Fail(c, d, "linear type under an ordinary pointer")
  end
end PointerBase;

(*@ purpose: Выполнить проход pass (1 .. 4) для описания типа d.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, d) & (Ast.Kind(c.tree, d) = Ast.NTypeDecl)
    pre 22: (pass >= 1) & (pass <= 4)
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^
    example: проход 2 для T = pointer to TDesc разрешает указатель
*)
procedure Pass(c: CheckCtx.Ctx; d, pass: integer);
  var tn, t: integer; isPtr: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, d) & (Ast.Kind(c.tree, d) = Ast.NTypeDecl), 21);
  assert((pass >= 1) & (pass <= 4), 22);
  tn := Ast.Child(c.tree, d, 0);
  isPtr := Ast.Kind(c.tree, tn) = Ast.NPointerType;
  t := Sem.TypeOf(c.sem, d);
  if pass = 1 then Announce(c, d)
  elsif (pass = 2) & isPtr or (pass = 3) & ~isPtr then Complete(c, d)
  elsif (pass = 4) & (t # Types.NoType) & (Ast.Kind(c.tree, tn) = Ast.NRecordType) then
    if SelfContained(c, t) then CheckCtx.Fail(c, d, "recursive record type") end
  elsif (pass = 4) & (t # Types.NoType) & isPtr then PointerBase(c, d, t)
  end
end Pass;

(*@ purpose: Проверить все описания типов списка описаний first (прочие узлы пропускаются).
    pre 20: c # nil
    pre 21: (first = Ast.NoNode) or Ast.IsNode(c.tree, first)
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^
    example: type T = pointer to TDesc; TDesc = record next: T end -- без ошибок
*)
procedure Section*(c: CheckCtx.Ctx; first: integer);
  var d, pass: integer;
begin
  assert(c # nil, 20);
  assert((first = Ast.NoNode) or Ast.IsNode(c.tree, first), 21);
  for pass := 1 to 4 do
    d := first;
    (*@ invariant -: описания до d обработаны в этом проходе
        variant: Ast.Count(c.tree) - d
    *)
    while d # Ast.NoNode do
      if Ast.Kind(c.tree, d) = Ast.NTypeDecl then Pass(c, d, pass) end;
      d := Ast.Next(c.tree, d)
    end
  end
end Section;

end CheckTypeDecl.
