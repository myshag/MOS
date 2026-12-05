(*@ module: Symbols
    kind: adt
    purpose: Таблица символов: области видимости и описанные в них объекты Оберона-К.
    invariant 100: Valid
    note: Объект -- номер в пуле, 0 (NoObj) означает отсутствие. Область -- номер, 1 (Universe)
      создаётся вместе с таблицей и хранит предописанные имена; у остальных областей есть
      родитель. Объект принадлежит одной области, в области не бывает двух объектов с
      одним именем. Имена -- номера из Names, типы -- номера из Types. Поля объекта читает
      Get и меняет Set; смысл поля Aux зависит от вида объекта и задаётся вызывающим.
      Ёмкость фиксирована: MaxObjects объектов и MaxScopes областей.
*)
module Symbols;

const
  NoObj* = 0;
  Universe* = 1;
  MaxObjects* = 40000;
  MaxScopes* = 5000;
  (* виды объектов *)
  OConst* = 1; OType* = 2; OVar* = 3; OParam* = 4; OVarParam* = 5; OProc* = 6; OModule* = 7;
  OBuiltin* = 8;
  MaxKind* = 8;
  (* поля, читаемые Get и меняемые Set *)
  FKind* = 0; FName* = 1; FType* = 2; FValue* = 3; FAux* = 4; FFlags* = 5; FScope* = 6; FNext* = 7;
  MaxField* = 7;
  Exported* = 1;           (* бит признака экспорта в FFlags *)
  Interrupt* = 2;          (* бит FFlags процедуры: обработчик прерывания (Y-4) *)

type
  Table* = pointer to TableDesc;
  ObjRec = record
    kind, name, ty, aux, flags, scope, next: integer;
    value: longint
  end;
  ScopeRec = record
    parent, first, last: integer
  end;
  Objs = pointer to array of ObjRec;
  Scopes = pointer to array of ScopeRec;
  TableDesc = record
    n: integer;            (* объекты objs[0..n), нулевой зарезервирован *)
    ns: integer;           (* области scopes[0..ns), нулевая зарезервирована *)
    objs: Objs;
    scopes: Scopes
  end;

(*@ purpose: Инвариант типа: пулы на месте, счётчики в пределах, область Universe существует.
    modifies: -
*)
procedure Valid(t: Table): boolean;
begin
  return (t # nil) & (t.objs # nil) & (t.scopes # nil)
    & (t.n >= 1) & (t.n <= MaxObjects) & (t.n <= len(t.objs^))
    & (t.ns >= 2) & (t.ns <= MaxScopes) & (t.ns <= len(t.scopes^))
end Valid;

(*@ purpose: Число зарезервированных и занятых номеров объектов; настоящие -- 1 .. ObjCount - 1.
    pre 20: t # nil
    post 60: (result >= 1) & (result <= MaxObjects)
    modifies: -
    example: ObjCount(New()) = 1
*)
procedure ObjCount*(t: Table): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  result := t.n;
  assert((result >= 1) & (result <= MaxObjects), 60);
  return result
end ObjCount;

(*@ purpose: Следующий свободный номер области; настоящие -- 1 .. ScopeCount - 1.
    pre 20: t # nil
    post 60: (result >= 2) & (result <= MaxScopes)
    modifies: -
    example: ScopeCount(New()) = 2
*)
procedure ScopeCount*(t: Table): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  result := t.ns;
  assert((result >= 2) & (result <= MaxScopes), 60);
  return result
end ScopeCount;

(*@ purpose: Таблица с одной пустой областью Universe.
    post 60: result # nil
    post 61: (ObjCount(result) = 1) & (ScopeCount(result) = 2)
    modifies: -
    example: ScopeCount(New()) = 2
*)
procedure New*(): Table;
  var result: Table;
begin
  new(result);
  new(result.objs, MaxObjects); new(result.scopes, MaxScopes);
  result.n := 1; result.ns := 2;
  result.scopes[Universe].parent := 0;
  result.scopes[Universe].first := NoObj; result.scopes[Universe].last := NoObj;
  assert(result # nil, 60);
  assert((ObjCount(result) = 1) & (ScopeCount(result) = 2), 61);
  assert(Valid(result), 100);
  return result
end New;

(*@ purpose: Создать область с родителем parent.
    pre 20: t # nil
    pre 21: (parent >= Universe) & (parent < ScopeCount(t))
    pre 22: ScopeCount(t) < MaxScopes
    old oldCount: ScopeCount(t)
    post 60: result = oldCount
    post 61: ScopeCount(t) = oldCount + 1
    modifies: t^
    example: NewScope(t, Universe) = 2 в новой таблице
*)
procedure NewScope*(t: Table; parent: integer): integer;
  var result, oldCount: integer;
begin
  assert(t # nil, 20);
  assert((parent >= Universe) & (parent < ScopeCount(t)), 21);
  assert(ScopeCount(t) < MaxScopes, 22);
  oldCount := ScopeCount(t);
  result := t.ns; inc(t.ns);
  t.scopes[result].parent := parent;
  t.scopes[result].first := NoObj; t.scopes[result].last := NoObj;
  assert(result = oldCount, 60);
  assert(ScopeCount(t) = oldCount + 1, 61);
  assert(Valid(t), 100);
  return result
end NewScope;

(*@ purpose: Первый объект области scope (в порядке добавления) или NoObj.
    pre 20: t # nil
    pre 21: (scope >= Universe) & (scope < ScopeCount(t))
    post 60: (result = NoObj) or (result < ObjCount(t))
    modifies: -
    example: First(New(), Universe) = NoObj
*)
procedure First*(t: Table; scope: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((scope >= Universe) & (scope < ScopeCount(t)), 21);
  result := t.scopes[scope].first;
  assert((result = NoObj) or (result < ObjCount(t)), 60);
  return result
end First;

(*@ purpose: Объект с именем name в области scope (родители не просматриваются) или NoObj.
    pre 20: t # nil
    pre 21: (scope >= Universe) & (scope < ScopeCount(t))
    post 60: (result = NoObj) or (result < ObjCount(t))
    modifies: -
    example: Find(New(), Universe, 5) = NoObj
*)
procedure Find*(t: Table; scope, name: integer): integer;
  var result, o: integer;
begin
  assert(t # nil, 20);
  assert((scope >= Universe) & (scope < ScopeCount(t)), 21);
  result := NoObj; o := t.scopes[scope].first;
  (*@ invariant -: result -- объект с именем name среди пройденных; o -- следующий кандидат
      variant: ObjCount(t) - o
  *)
  while (o # NoObj) & (result = NoObj) do
    if t.objs[o].name = name then result := o end;
    o := t.objs[o].next
  end;
  assert((result = NoObj) or (result < ObjCount(t)), 60);
  return result
end Find;

(*@ purpose: Объект с именем name в области scope или в ближайшем родителе, где он есть.
    pre 20: t # nil
    pre 21: (scope >= Universe) & (scope < ScopeCount(t))
    post 60: (result = NoObj) or (result < ObjCount(t))
    modifies: -
    example: имя из Universe находится из любой области
*)
procedure Lookup*(t: Table; scope, name: integer): integer;
  var result, s: integer;
begin
  assert(t # nil, 20);
  assert((scope >= Universe) & (scope < ScopeCount(t)), 21);
  result := NoObj; s := scope;
  (*@ invariant -: result -- объект найден в областях от scope до s (не включая s)
      variant: s
  *)
  while (s >= Universe) & (result = NoObj) do
    result := Find(t, s, name);
    s := t.scopes[s].parent
  end;
  assert((result = NoObj) or (result < ObjCount(t)), 60);
  return result
end Lookup;

(*@ purpose: Добавить в область scope объект вида kind с именем name и типом ty (0 -- без типа).
    pre 20: t # nil
    pre 21: (scope >= Universe) & (scope < ScopeCount(t))
    pre 22: (kind >= OConst) & (kind <= MaxKind)
    pre 23: name >= 0
    pre 24: ObjCount(t) < MaxObjects
    pre 25: Find(t, scope, name) = NoObj
    pre 26: ty >= 0
    old oldCount: ObjCount(t)
    post 60: result = oldCount
    post 61: ObjCount(t) = oldCount + 1
    post 62: Find(t, scope, name) = result
    modifies: t^
    example: Add(t, Universe, 0, OType, 3) -- тип с именем 0
*)
procedure Add*(t: Table; scope, kind, name, ty: integer): integer;
  var result, oldCount: integer;
begin
  assert(t # nil, 20);
  assert((scope >= Universe) & (scope < ScopeCount(t)), 21);
  assert((kind >= OConst) & (kind <= MaxKind), 22);
  assert(name >= 0, 23);
  assert(ObjCount(t) < MaxObjects, 24);
  assert(Find(t, scope, name) = NoObj, 25);
  assert(ty >= 0, 26);
  oldCount := ObjCount(t);
  result := t.n; inc(t.n);
  t.objs[result].kind := kind; t.objs[result].name := name; t.objs[result].ty := ty;
  t.objs[result].aux := 0; t.objs[result].flags := 0; t.objs[result].scope := scope;
  t.objs[result].next := NoObj; t.objs[result].value := 0;
  if t.scopes[scope].last = NoObj then t.scopes[scope].first := result
  else t.objs[t.scopes[scope].last].next := result
  end;
  t.scopes[scope].last := result;
  assert(result = oldCount, 60);
  assert(ObjCount(t) = oldCount + 1, 61);
  assert(Find(t, scope, name) = result, 62);
  assert(Valid(t), 100);
  return result
end Add;

(*@ purpose: Поле field объекта obj (FKind .. FNext); FNext -- следующий объект области или NoObj.
    pre 20: t # nil
    pre 21: (obj >= 1) & (obj < ObjCount(t))
    pre 22: (field >= FKind) & (field <= MaxField)
    modifies: -
    example: Get(t, o, FKind) = OType для объекта-типа
*)
procedure Get*(t: Table; obj, field: integer): longint;
  var result: longint;
begin
  assert(t # nil, 20);
  assert((obj >= 1) & (obj < ObjCount(t)), 21);
  assert((field >= FKind) & (field <= MaxField), 22);
  if field = FKind then result := t.objs[obj].kind
  elsif field = FName then result := t.objs[obj].name
  elsif field = FType then result := t.objs[obj].ty
  elsif field = FValue then result := t.objs[obj].value
  elsif field = FAux then result := t.objs[obj].aux
  elsif field = FFlags then result := t.objs[obj].flags
  elsif field = FScope then result := t.objs[obj].scope
  else result := t.objs[obj].next
  end;
  return result
end Get;

(*@ purpose: Изменить тип, значение, Aux или флаги объекта obj (поля FType, FValue, FAux, FFlags).
    pre 20: t # nil
    pre 21: (obj >= 1) & (obj < ObjCount(t))
    pre 22: (field = FType) or (field = FValue) or (field = FAux) or (field = FFlags)
    pre 23: (field # FType) or ((v >= 0) & (v <= max(integer)))
    post 60: Get(t, obj, field) = v
    modifies: t^
    example: Set(t, o, FValue, 10) -- значение константы 10
*)
procedure Set*(t: Table; obj, field: integer; v: longint);
begin
  assert(t # nil, 20);
  assert((obj >= 1) & (obj < ObjCount(t)), 21);
  assert((field = FType) or (field = FValue) or (field = FAux) or (field = FFlags), 22);
  assert((field # FType) or ((v >= 0) & (v <= max(integer))), 23);
  if field = FType then t.objs[obj].ty := short(v)
  elsif field = FValue then t.objs[obj].value := v
  elsif field = FAux then t.objs[obj].aux := short(v)
  else t.objs[obj].flags := short(v)
  end;
  assert(Get(t, obj, field) = v, 60);
  assert(Valid(t), 100)
end Set;

end Symbols.
