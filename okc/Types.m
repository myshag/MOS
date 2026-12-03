(*@ module: Types
    kind: adt
    purpose: Пул типов Оберона-К: базовые типы, массивы, записи, указатели, процедурные типы.
    invariant 100: Valid
    note: Тип -- номер в пуле. Номер 0 (NoType) означает отсутствие типа (например, процедура
      без результата). Базовые типы заранее лежат в пуле под номерами, равными их видам:
      TBool = 1 ... TNil = 9. Остальные типы создаёт Make; каждый вызов даёт новый тип, поэтому
      два описания записи -- два разных типа. Члены (поля записи или параметры процедурного
      типа) хранятся списком в порядке добавления. Имена -- номера из Names. Ёмкость
      фиксирована: MaxTypes типов и MaxMembers членов. Родство типов -- в TypeRel.
      Контракт (KContract, PROCESSES.md, раздел 4.1) хранит членами сообщения (флаг MClient
      или MServer, тип -- сообщение), затем состояния (MState или MRest, имя -- имя
      состояния, тип -- сам контракт), за каждым -- его переходы (MTrans, тип -- сообщение,
      имя -- номер целевого состояния среди состояний). Конец канала (KEndpoint) -- база
      контракт, длина Client или Server.
*)
module Types;

const
  NoType* = 0;
  TBool* = 1; TChar* = 2; TInt* = 3; TLong* = 4; TReal* = 5; TLongReal* = 6; TSet* = 7;
  TString* = 8; TNil* = 9;
  KArray* = 10; KRecord* = 11; KPointer* = 12; KProc* = 13; KContract* = 14; KEndpoint* = 15;
  MaxKind* = 15;
  Open* = -1;               (* длина открытого массива *)
  Linear* = 1;              (* длина (Len) линейного указателя; у обычного -- 0 *)
  Client* = 0; Server* = 1; (* длина конца канала: сторона *)
  MClient* = 0; MServer* = 1; MState* = 2; MRest* = 3; MTrans* = 4;  (* члены контракта *)
  MaxTypes* = 20000;
  MaxMembers* = 60000;

type
  Table* = pointer to TableDesc;
  TypeRec = record
    kind, base, len: integer;
    first, last, count: integer      (* список членов: первый, последний, число *)
  end;
  MemberRec = record
    name, ty, flag, next: integer
  end;
  Types = pointer to array of TypeRec;
  Members = pointer to array of MemberRec;
  TableDesc = record
    n: integer;                      (* типы types[0..n) *)
    m: integer;                      (* члены members[0..m) *)
    types: Types;
    members: Members
  end;

(*@ purpose: Инвариант типа: пулы на месте, счётчики в пределах, базовые типы занимают места 1..9.
    modifies: -
*)
procedure Valid(t: Table): boolean;
begin
  return (t # nil) & (t.types # nil) & (t.members # nil)
    & (t.n >= TNil + 1) & (t.n <= MaxTypes) & (t.n <= len(t.types^))
    & (t.m >= 0) & (t.m <= MaxMembers) & (t.m <= len(t.members^))
end Valid;

(*@ purpose: Следующий свободный номер типа; настоящие типы -- 1 .. Count - 1.
    pre 20: t # nil
    post 60: (result >= TNil + 1) & (result <= MaxTypes)
    modifies: -
    example: Count(New()) = 10
*)
procedure Count*(t: Table): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  result := t.n;
  assert((result >= TNil + 1) & (result <= MaxTypes), 60);
  return result
end Count;

(*@ purpose: Пул с одними базовыми типами.
    post 60: result # nil
    post 61: Count(result) = TNil + 1
    modifies: -
    example: Kind(New(), TInt) = TInt
*)
procedure New*(): Table;
  var result: Table; k: integer;
begin
  new(result);
  new(result.types, MaxTypes); new(result.members, MaxMembers);
  result.n := TNil + 1; result.m := 0;
  for k := 0 to TNil do
    result.types[k].kind := k; result.types[k].base := NoType; result.types[k].len := 0;
    result.types[k].first := -1; result.types[k].last := -1; result.types[k].count := 0
  end;
  assert(result # nil, 60);
  assert(Count(result) = TNil + 1, 61);
  assert(Valid(result), 100);
  return result
end New;

(*@ purpose: Вид типа i: базовый (1..9) или KArray, KRecord, KPointer, KProc, KContract,
      KEndpoint.
    pre 20: t # nil
    pre 21: (i >= 1) & (i < Count(t))
    post 60: (result >= 1) & (result <= MaxKind)
    modifies: -
    example: Kind(New(), TInt) = TInt
*)
procedure Kind*(t: Table; i: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((i >= 1) & (i < Count(t)), 21);
  result := t.types[i].kind;
  assert((result >= 1) & (result <= MaxKind), 60);
  return result
end Kind;

(*@ purpose: Базовый тип: элемент массива, цель указателя или результат процедурного типа
      (NoType, если результата нет); для остальных видов NoType.
    pre 20: t # nil
    pre 21: (i >= 1) & (i < Count(t))
    post 60: (result >= 0) & (result < Count(t))
    modifies: -
    example: для Make(t, KPointer, r, 0) результат r
*)
procedure Base*(t: Table; i: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((i >= 1) & (i < Count(t)), 21);
  result := t.types[i].base;
  assert((result >= 0) & (result < Count(t)), 60);
  return result
end Base;

(*@ purpose: Длина массива (Open у открытого), длина текста у типа строки, Linear у линейного
      указателя; иначе 0.
    pre 20: t # nil
    pre 21: (i >= 1) & (i < Count(t))
    post 60: result >= Open
    modifies: -
    example: для Make(t, KArray, TChar, 8) результат 8
*)
procedure Len*(t: Table; i: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((i >= 1) & (i < Count(t)), 21);
  result := t.types[i].len;
  assert(result >= Open, 60);
  return result
end Len;

(*@ purpose: Число членов (полей записи или параметров процедурного типа) типа i.
    pre 20: t # nil
    pre 21: (i >= 1) & (i < Count(t))
    post 60: (result >= 0) & (result <= MaxMembers)
    modifies: -
    example: для новой записи результат 0
*)
procedure MemberCount*(t: Table; i: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((i >= 1) & (i < Count(t)), 21);
  result := t.types[i].count;
  assert((result >= 0) & (result <= MaxMembers), 60);
  return result
end MemberCount;

(*@ purpose: Можно создать ещё один тип и k членов.
    pre 20: t # nil
    modifies: -
    example: CanMake(New(), 0) = true
*)
procedure CanMake*(t: Table; k: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  result := (t.n < MaxTypes) & (t.m + k <= MaxMembers);
  return result
end CanMake;

(*@ purpose: Создать тип вида kind (KArray, KRecord, KPointer, KProc, KContract, KEndpoint или
      TString) с базой base и длиной length. Запись, процедурный тип и контракт создаются без
      членов.
    pre 20: t # nil
    pre 21: (kind = KArray) or (kind = KRecord) or (kind = KPointer) or (kind = KProc)
      or (kind = KContract) or (kind = KEndpoint) or (kind = TString)
    pre 22: CanMake(t, 0)
    pre 23: (base >= 0) & (base < Count(t))
    pre 24: (kind # KArray) or (base # NoType)
    pre 25: (kind # KPointer) or (base # NoType)
    pre 26: length >= Open
    old oldCount: Count(t)
    post 60: result = oldCount
    post 61: Count(t) = oldCount + 1
    post 62: (Kind(t, result) = kind) & (Base(t, result) = base)
    post 63: MemberCount(t, result) = 0
    modifies: t^
    example: Make(t, KArray, TChar, 8) -- массив из 8 знаков
*)
procedure Make*(t: Table; kind, base, length: integer): integer;
  var result, oldCount: integer;
begin
  assert(t # nil, 20);
  assert((kind = KArray) or (kind = KRecord) or (kind = KPointer) or (kind = KProc)
    or (kind = KContract) or (kind = KEndpoint) or (kind = TString), 21);
  assert(CanMake(t, 0), 22);
  assert((base >= 0) & (base < Count(t)), 23);
  assert((kind # KArray) or (base # NoType), 24);
  assert((kind # KPointer) or (base # NoType), 25);
  assert(length >= Open, 26);
  oldCount := Count(t);
  result := t.n;
  t.types[result].kind := kind; t.types[result].base := base; t.types[result].len := length;
  t.types[result].first := -1; t.types[result].last := -1; t.types[result].count := 0;
  inc(t.n);
  assert(result = oldCount, 60);
  assert(Count(t) = oldCount + 1, 61);
  assert((Kind(t, result) = kind) & (Base(t, result) = base), 62);
  assert(MemberCount(t, result) = 0, 63);
  assert(Valid(t), 100);
  return result
end Make;

(*@ purpose: Найти член номер k типа i: индекс в пуле членов.
    pre 20: t # nil
    pre 21: (i >= 1) & (i < Count(t))
    pre 22: (k >= 0) & (k < MemberCount(t, i))
    post 60: (result >= 0) & (result < t.m)
    modifies: -
    example: для первого члена результат -- индекс первого добавленного члена типа
*)
procedure Locate(t: Table; i, k: integer): integer;
  var result, j: integer;
begin
  assert(t # nil, 20);
  assert((i >= 1) & (i < Count(t)), 21);
  assert((k >= 0) & (k < MemberCount(t, i)), 22);
  result := t.types[i].first; j := 0;
  (*@ invariant -: result -- индекс члена номер j типа i
      variant: k - j
  *)
  while j < k do result := t.members[result].next; inc(j) end;
  assert((result >= 0) & (result < t.m), 60);
  return result
end Locate;

(*@ purpose: Имя члена номер k типа i (номер в таблице Names).
    pre 20: t # nil
    pre 21: (i >= 1) & (i < Count(t))
    pre 22: (k >= 0) & (k < MemberCount(t, i))
    post 60: result >= 0
    modifies: -
    example: после AddMember(t, r, 5, TInt, 0): MemberName(t, r, 0) = 5
*)
procedure MemberName*(t: Table; i, k: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((i >= 1) & (i < Count(t)), 21);
  assert((k >= 0) & (k < MemberCount(t, i)), 22);
  result := t.members[Locate(t, i, k)].name;
  assert(result >= 0, 60);
  return result
end MemberName;

(*@ purpose: Тип члена номер k типа i.
    pre 20: t # nil
    pre 21: (i >= 1) & (i < Count(t))
    pre 22: (k >= 0) & (k < MemberCount(t, i))
    post 60: (result >= 1) & (result < Count(t))
    modifies: -
    example: после AddMember(t, r, 5, TInt, 0): MemberType(t, r, 0) = TInt
*)
procedure MemberType*(t: Table; i, k: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((i >= 1) & (i < Count(t)), 21);
  assert((k >= 0) & (k < MemberCount(t, i)), 22);
  result := t.members[Locate(t, i, k)].ty;
  assert((result >= 1) & (result < Count(t)), 60);
  return result
end MemberType;

(*@ purpose: Признак члена номер k типа i: у параметра 1 для var, у поля 1 для экспорта,
      у члена контракта -- MClient .. MTrans.
    pre 20: t # nil
    pre 21: (i >= 1) & (i < Count(t))
    pre 22: (k >= 0) & (k < MemberCount(t, i))
    post 60: (result >= 0) & (result <= MTrans)
    modifies: -
    example: после AddMember(t, p, 5, TInt, 1): MemberFlag(t, p, 0) = 1
*)
procedure MemberFlag*(t: Table; i, k: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((i >= 1) & (i < Count(t)), 21);
  assert((k >= 0) & (k < MemberCount(t, i)), 22);
  result := t.members[Locate(t, i, k)].flag;
  assert((result >= 0) & (result <= MTrans), 60);
  return result
end MemberFlag;

(*@ purpose: Индекс члена типа i с именем name или -1, если такого нет.
    pre 20: t # nil
    pre 21: (i >= 1) & (i < Count(t))
    post 60: (result >= -1) & (result < MemberCount(t, i))
    modifies: -
    example: Find в записи без полей даёт -1
*)
procedure FindMember*(t: Table; i, name: integer): integer;
  var result, k, j: integer;
begin
  assert(t # nil, 20);
  assert((i >= 1) & (i < Count(t)), 21);
  result := -1; k := 0; j := t.types[i].first;
  (*@ invariant -: result -- индекс члена с именем name среди первых k или -1; j -- член k
      variant: MemberCount(t, i) - k
  *)
  while (k < MemberCount(t, i)) & (result < 0) do
    if t.members[j].name = name then result := k end;
    j := t.members[j].next; inc(k)
  end;
  assert((result >= -1) & (result < MemberCount(t, i)), 60);
  return result
end FindMember;

(*@ purpose: Добавить в запись или процедурный тип owner член с именем name и типом ty.
    pre 20: t # nil
    pre 21: (owner >= 1) & (owner < Count(t))
    pre 22: (Kind(t, owner) = KRecord) or (Kind(t, owner) = KProc)
      or (Kind(t, owner) = KContract)
    pre 23: CanMake(t, 1)
    pre 24: (ty >= 1) & (ty < Count(t))
    pre 25: (flag = 0) or (flag = 1)
      or (Kind(t, owner) = KContract) & (flag >= 0) & (flag <= MTrans)
    pre 26: (Kind(t, owner) # KRecord) or (FindMember(t, owner, name) < 0)
    pre 27: name >= 0
    old oldCount: MemberCount(t, owner)
    post 60: MemberCount(t, owner) = oldCount + 1
    post 61: (MemberName(t, owner, oldCount) = name) & (MemberType(t, owner, oldCount) = ty)
    post 62: MemberFlag(t, owner, oldCount) = flag
    modifies: t^
    example: AddMember(t, r, 5, TInt, 0) добавляет поле с именем 5
*)
procedure AddMember*(t: Table; owner, name, ty, flag: integer);
  var oldCount, m: integer;
begin
  assert(t # nil, 20);
  assert((owner >= 1) & (owner < Count(t)), 21);
  assert((Kind(t, owner) = KRecord) or (Kind(t, owner) = KProc) or (Kind(t, owner) = KContract),
    22);
  assert(CanMake(t, 1), 23);
  assert((ty >= 1) & (ty < Count(t)), 24);
  assert((flag = 0) or (flag = 1) or (Kind(t, owner) = KContract) & (flag >= 0)
    & (flag <= MTrans), 25);
  assert((Kind(t, owner) # KRecord) or (FindMember(t, owner, name) < 0), 26);
  assert(name >= 0, 27);
  oldCount := MemberCount(t, owner);
  m := t.m; inc(t.m);
  t.members[m].name := name; t.members[m].ty := ty;
  t.members[m].flag := flag; t.members[m].next := -1;
  if t.types[owner].last >= 0 then t.members[t.types[owner].last].next := m
  else t.types[owner].first := m
  end;
  t.types[owner].last := m;
  inc(t.types[owner].count);
  assert(MemberCount(t, owner) = oldCount + 1, 60);
  assert((MemberName(t, owner, oldCount) = name) & (MemberType(t, owner, oldCount) = ty), 61);
  assert(MemberFlag(t, owner, oldCount) = flag, 62);
  assert(Valid(t), 100)
end AddMember;

end Types.
