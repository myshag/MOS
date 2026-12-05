(*@ module: Ast
    kind: adt
    purpose: Пул узлов синтаксического дерева Оберона и пул строк к нему.
    invariant 100: Valid
    note: Узел -- номер в пуле. Номер 0 (NoNode) означает отсутствие узла, настоящие узлы
      нумеруются с 1 в порядке создания. Дерево строится снизу вверх: дочерний узел всегда
      создан раньше родителя (SetChild требует c < n), следующий в списке -- позже
      предыдущего (SetNext требует m > n). Из этого не следует отсутствие циклов: ссылки на
      детей идут вниз по номерам, а next -- вверх. Для деревьев парсера все дети и элементы
      списков узла имеют номера меньше его собственного; поэтому обходы рекурсивно
      спускаются только в узлы с меньшим номером, чем у текущего, и номер служит вариантом.
      Узлы можно разделять: несколько переменных одного описания делят один узел типа.
      Соглашения о полях по видам узлов -- в комментарии ниже.
*)

(* У узла: вид, позиция, до 4 детей c0..c3, ссылка next на следующий в списке, номер
   строки str (или NoStr) и число val. Соглашения о полях по видам (списки через next):
     NModule: str имя; val номер строки имени после end (или NoStr);
       c0 импорт; c1 описания; c2 тело; c3 заголовочная аннотация.
     NImport: str имя.
     NConstDecl: str имя; val 1 если экспорт; c0 выражение.
     NTypeDecl: str имя; val 1 если экспорт; c0 тип.
     NVarDecl: str имя; val 1 если экспорт; c0 тип.
     NProcDecl: str имя; val 1 если экспорт; c0 параметры; c1 тип результата;
       c2 локальные описания; c3 тело.
     NForward: как NProcDecl, но c2 и c3 пусты.
     NParam: str имя; val 1 если var; c0 тип.
     NAnnot: str текст аннотации; позиция -- позиция лексемы. Стоит в списках описаний
       и операторов перед тем, к чему относится, у модуля -- в c3.
     NArrayType: c0 длины (список выражений, пусто у открытого массива); c1 элемент.
     NRecordType: c0 поля (список NField).
     NField: str имя; val 1 если экспорт; c0 тип.
     NPointerType: c0 базовый тип; val 1 у линейного указателя (linear pointer).
     NProcType: c0 параметры; c1 тип результата.
     NIdent: str имя; c0 имя модуля-квалификатора (NIdent) или пусто.
     NIntLit: val значение.
     NRealLit: str текст числа.
     NCharLit: val код знака.
     NStringLit: str текст без кавычек.
     NNil: без полей.
     NSet: c0 элементы (список NElement).
     NElement: c0 нижняя граница или единственное значение; c1 верхняя граница или пусто.
     NSelect: str имя поля; c0 основа.
     NIndex: c0 основа; c1 индексы (список).
     NDeref: c0 основа.
     NCall: c0 вызываемое обозначение; c1 аргументы (список).
     NUnary: val вид лексемы операции (Scan.Plus, Scan.Minus, Scan.Tilde); c0 операнд.
     NBinary: val вид лексемы операции (Scan.Plus и т. д., а также Scan.KwDiv, KwMod, KwOr,
       KwIn, KwIs); c0 левый операнд; c1 правый.
     NAssign: c0 левая часть; c1 правая.
     NCallStmt: c0 обозначение; c1 аргументы; val 1 если были скобки.
     endLine у NConstDecl, NTypeDecl, NVarDecl: 1 у первого описания раздела, иначе 0.
     NIf: c0 условие; c1 оператор then; c2 ветвь else (elsif -- вложенный NIf в ней, val 1).
     NCase: c0 выражение; c1 варианты (список NArm); c2 ветвь else.
     NArm: c0 метки (список NRange); c1 операторы.
     NRange: c0 значение или нижняя граница; c1 верхняя граница или пусто.
     NWhile: c0 условие; c1 тело.
     NRepeat: c0 тело; c1 условие.
     NFor: str переменная; c0 начало; c1 конец; c2 шаг или пусто; c3 тело.
     NReturn: c0 выражение или пусто.
   Процессы и каналы (PROCESSES.md):
     NContractType: c0 сообщения (список NMessage); c1 состояния (список NState).
     NMessage: val 0 -- шлёт клиент, 1 -- сервер; c0 тип сообщения (NIdent).
     NState: str имя; val 1 у состояния покоя (rest); c0 переходы (список NTransition).
     NTransition: str имя целевого состояния; c0 тип сообщения (NIdent).
     NEndpointType: val 0 -- client of, 1 -- server of; c0 контракт (NIdent).
     NSpawn: c0 процедура (обозначение); c1 аргументы (список).
     NSelectStmt: c0 альтернативы (список NAlt); c1 ветвь else.
     NAlt: c0 операция (обозначение receive или closed); c1 аргументы; c2 операторы.
*)
module Ast;

import Strings;

const
  MaxNodes* = 300000;          (* наибольшее число узлов, считая зарезервированный нулевой *)
  MaxStringBytes* = 4000000;   (* наибольший суммарный размер строк пула с завершающими 0X *)
  NoNode* = 0;
  NoStr* = -1;

  (* виды узлов *)
  NModule* = 1; NImport* = 2; NConstDecl* = 3; NTypeDecl* = 4; NVarDecl* = 5;
  NProcDecl* = 6; NForward* = 7; NParam* = 8; NAnnot* = 9;
  NArrayType* = 10; NRecordType* = 11; NField* = 12; NPointerType* = 13; NProcType* = 14;
  NIdent* = 15; NIntLit* = 16; NRealLit* = 17; NCharLit* = 18; NStringLit* = 19; NNil* = 20;
  NSet* = 21; NElement* = 22; NSelect* = 23; NIndex* = 24; NDeref* = 25; NCall* = 26;
  NUnary* = 27; NBinary* = 28;
  NAssign* = 29; NCallStmt* = 30; NIf* = 31; NCase* = 32; NArm* = 33; NRange* = 34;
  NWhile* = 35; NRepeat* = 36; NFor* = 37; NReturn* = 38;
  NContractType* = 39; NMessage* = 40; NState* = 41; NTransition* = 42; NEndpointType* = 43;
  NSpawn* = 44; NSelectStmt* = 45; NAlt* = 46;
  MaxKind* = 46;

  Children* = 4;               (* число дочерних ссылок узла *)
  InitNodes = 256;
  InitStrings = 64;
  InitChars = 4096;

type
  Tree* = pointer to TreeDesc;
  Node = record
    kind, line, col, next, str, endLine: integer;
    c: array Children of integer;
    val: longint
  end;
  Nodes = pointer to array of Node;
  Chars = pointer to array of char;
  Offsets = pointer to array of integer;
  TreeDesc = record
    n: integer;               (* число занятых номеров, включая нулевой: nodes[0..n) *)
    nodes: Nodes;
    ns: integer;              (* число строк: offs[0..ns) *)
    offs: Offsets;            (* начало строки в chars *)
    chars: Chars;
    nchars: integer           (* занято в chars *)
  end;

(*@ purpose: Инвариант типа: пулы существуют и счётчики в пределах.
    modifies: -
*)
procedure Valid(t: Tree): boolean;
begin
  return (t # nil) & (t.nodes # nil) & (t.offs # nil) & (t.chars # nil)
    & (t.n >= 1) & (t.n <= MaxNodes) & (t.n <= len(t.nodes^))
    & (t.ns >= 0) & (t.ns <= len(t.offs^))
    & (t.nchars >= 0) & (t.nchars <= MaxStringBytes) & (t.nchars <= len(t.chars^))
end Valid;

(*@ purpose: Увеличить ёмкость пула узлов вдвое, но не выше MaxNodes.
    pre 20: Valid(t)
    pre 21: t.n >= len(t.nodes^)
    pre 22: t.n < MaxNodes
    post 60: len(t.nodes^) > t.n
    modifies: t^
*)
procedure GrowNodes(t: Tree);
  var bigger: Nodes; room, i: integer;
begin
  assert(Valid(t), 20);
  assert(t.n >= len(t.nodes^), 21);
  assert(t.n < MaxNodes, 22);
  room := 2 * len(t.nodes^);
  if room > MaxNodes then room := MaxNodes end;
  new(bigger, room);
  i := 0;
  (*@ invariant -: bigger[0..i) -- копия nodes[0..i)
      variant: t.n - i
  *)
  while i < t.n do bigger[i] := t.nodes[i]; inc(i) end;
  t.nodes := bigger;
  assert(len(t.nodes^) > t.n, 60)
end GrowNodes;

(*@ purpose: Увеличить ёмкость таблицы начал строк вдвое.
    pre 20: Valid(t)
    pre 21: t.ns >= len(t.offs^)
    post 60: len(t.offs^) > t.ns
    modifies: t^
*)
procedure GrowOffs(t: Tree);
  var bigger: Offsets; i: integer;
begin
  assert(Valid(t), 20);
  assert(t.ns >= len(t.offs^), 21);
  new(bigger, 2 * len(t.offs^));
  i := 0;
  (*@ invariant -: bigger[0..i) -- копия offs[0..i)
      variant: t.ns - i
  *)
  while i < t.ns do bigger[i] := t.offs[i]; inc(i) end;
  t.offs := bigger;
  assert(len(t.offs^) > t.ns, 60)
end GrowOffs;

(*@ purpose: Увеличить буфер знаков, чтобы поместилось need байтов, но не выше MaxStringBytes.
    pre 20: Valid(t)
    pre 21: (need >= t.nchars) & (need <= MaxStringBytes)
    post 60: len(t.chars^) >= need
    modifies: t^
*)
procedure GrowChars(t: Tree; need: integer);
  var bigger: Chars; room, i: integer;
begin
  assert(Valid(t), 20);
  assert((need >= t.nchars) & (need <= MaxStringBytes), 21);
  room := len(t.chars^);
  (*@ invariant -: room -- степень удвоения исходной ёмкости, не выше MaxStringBytes
      variant: MaxStringBytes - room
  *)
  while (room < need) & (room < MaxStringBytes) do
    if room > MaxStringBytes div 2 then room := MaxStringBytes else room := 2 * room end
  end;
  new(bigger, room);
  i := 0;
  (*@ invariant -: bigger[0..i) -- копия chars[0..i)
      variant: t.nchars - i
  *)
  while i < t.nchars do bigger[i] := t.chars[i]; inc(i) end;
  t.chars := bigger;
  assert(len(t.chars^) >= need, 60)
end GrowChars;

(*@ purpose: Следующий свободный номер узла; настоящие узлы -- 1 .. Count - 1.
    pre 20: t # nil
    post 60: (result >= 1) & (result <= MaxNodes)
    modifies: -
    example: Count(New()) = 1
*)
procedure Count*(t: Tree): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  result := t.n;
  assert((result >= 1) & (result <= MaxNodes), 60);
  return result
end Count;

(*@ purpose: Число строк в пуле.
    pre 20: t # nil
    post 60: result >= 0
    modifies: -
    example: StringCount(New()) = 0
*)
procedure StringCount*(t: Tree): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  result := t.ns;
  assert(result >= 0, 60);
  return result
end StringCount;

(*@ purpose: Создать пустое дерево: только зарезервированный нулевой узел, строк нет.
    post 60: result # nil
    post 61: (Count(result) = 1) & (StringCount(result) = 0)
    modifies: -
    example: Count(New()) = 1
*)
procedure New*(): Tree;
  var result: Tree;
begin
  new(result);
  new(result.nodes, InitNodes); new(result.offs, InitStrings); new(result.chars, InitChars);
  result.n := 1; result.ns := 0; result.nchars := 0;
  result.nodes[0].kind := 0; result.nodes[0].line := 1; result.nodes[0].col := 1;
  assert(result # nil, 60);
  assert((Count(result) = 1) & (StringCount(result) = 0), 61);
  assert(Valid(result), 100);
  return result
end New;

(*@ purpose: Пул узлов заполнен, Add недопустим.
    pre 20: t # nil
    post 60: result = (Count(t) >= MaxNodes)
    modifies: -
    example: Full(New()) = false
*)
procedure Full*(t: Tree): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  result := t.n >= MaxNodes;
  assert(result = (Count(t) >= MaxNodes), 60);
  return result
end Full;

(*@ purpose: n -- номер существующего узла.
    pre 20: t # nil
    post 60: result = ((n >= 1) & (n < Count(t)))
    modifies: -
    example: IsNode(New(), 0) = false
*)
procedure IsNode*(t: Tree; n: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  result := (n >= 1) & (n < t.n);
  assert(result = ((n >= 1) & (n < Count(t))), 60);
  return result
end IsNode;

(*@ purpose: Вид узла n.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    post 60: (result >= 1) & (result <= MaxKind)
    modifies: -
    example: после Add(t, NNil, 1, 1) вернувшего n: Kind(t, n) = NNil
*)
procedure Kind*(t: Tree; n: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  result := t.nodes[n].kind;
  assert((result >= 1) & (result <= MaxKind), 60);
  return result
end Kind;

(*@ purpose: Строка узла n.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    post 60: result >= 1
    modifies: -
    example: после Add(t, NNil, 3, 5) вернувшего n: Line(t, n) = 3
*)
procedure Line*(t: Tree; n: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  result := t.nodes[n].line;
  assert(result >= 1, 60);
  return result
end Line;

(*@ purpose: Столбец узла n.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    post 60: result >= 1
    modifies: -
    example: после Add(t, NNil, 3, 5) вернувшего n: Col(t, n) = 5
*)
procedure Col*(t: Tree; n: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  result := t.nodes[n].col;
  assert(result >= 1, 60);
  return result
end Col;

(*@ purpose: Число val узла n.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    modifies: -
    example: у только что добавленного узла Val = 0
*)
procedure Val*(t: Tree; n: integer): longint;
  var result: longint;
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  result := t.nodes[n].val;
  return result
end Val;

(*@ purpose: Номер строки узла n в пуле строк или NoStr.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    post 60: (result = NoStr) or (result >= 0) & (result < StringCount(t))
    modifies: -
    example: у только что добавленного узла Str = NoStr
*)
procedure Str*(t: Tree; n: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  result := t.nodes[n].str;
  assert((result = NoStr) or (result >= 0) & (result < StringCount(t)), 60);
  return result
end Str;

(*@ purpose: Следующий узел списка после n или NoNode.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    post 60: (result = NoNode) or (result > n) & (result < Count(t))
    modifies: -
    example: у только что добавленного узла Next = NoNode
*)
procedure Next*(t: Tree; n: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  result := t.nodes[n].next;
  assert((result = NoNode) or (result > n) & (result < Count(t)), 60);
  return result
end Next;

(*@ purpose: Дочерний узел номер slot узла n или NoNode.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    pre 22: (slot >= 0) & (slot < Children)
    post 60: (result = NoNode) or (result >= 1) & (result < n)
    modifies: -
    example: у только что добавленного узла Child(t, n, 0) = NoNode
*)
procedure Child*(t: Tree; n, slot: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  assert((slot >= 0) & (slot < Children), 22);
  result := t.nodes[n].c[slot];
  assert((result = NoNode) or (result >= 1) & (result < n), 60);
  return result
end Child;

(*@ purpose: Добавить узел вида kind; все ссылки пусты, val = 0.
    pre 20: t # nil
    pre 21: ~Full(t)
    pre 22: (kind >= 1) & (kind <= MaxKind)
    pre 23: (line >= 1) & (col >= 1)
    old oldCount: Count(t)
    post 60: result = oldCount
    post 61: Count(t) = oldCount + 1
    post 62: (Kind(t, result) = kind) & (Line(t, result) = line) & (Col(t, result) = col)
    post 63: (Str(t, result) = NoStr) & (Next(t, result) = NoNode) & (Val(t, result) = 0)
    post -: все дети нового узла пусты; остальные узлы не изменились
    modifies: t^
    example: Add(New(), NNil, 1, 1) = 1
*)
procedure Add*(t: Tree; kind, line, col: integer): integer;
  var result, oldCount, k: integer;
begin
  assert(t # nil, 20);
  assert(~Full(t), 21);
  assert((kind >= 1) & (kind <= MaxKind), 22);
  assert((line >= 1) & (col >= 1), 23);
  oldCount := Count(t);
  if t.n >= len(t.nodes^) then GrowNodes(t) end;
  result := t.n;
  t.nodes[result].kind := kind; t.nodes[result].line := line; t.nodes[result].col := col;
  t.nodes[result].next := NoNode; t.nodes[result].str := NoStr; t.nodes[result].val := 0;
  t.nodes[result].endLine := 0;
  for k := 0 to Children - 1 do t.nodes[result].c[k] := NoNode end;
  inc(t.n);
  assert(result = oldCount, 60);
  assert(Count(t) = oldCount + 1, 61);
  assert((Kind(t, result) = kind) & (Line(t, result) = line) & (Col(t, result) = col), 62);
  assert((Str(t, result) = NoStr) & (Next(t, result) = NoNode) & (Val(t, result) = 0), 63);
  assert(Valid(t), 100);
  return result
end Add;

(*@ purpose: Задать число val узла n.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    post 60: Val(t, n) = v
    modifies: t^
    example: SetVal(t, n, 42): Val(t, n) = 42
*)
procedure SetVal*(t: Tree; n: integer; v: longint);
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  t.nodes[n].val := v;
  assert(Val(t, n) = v, 60);
  assert(Valid(t), 100)
end SetVal;

(*@ purpose: Последняя строка узла n (у процедуры -- строка слова end); 0, если не задана.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    post 60: result >= 0
    modifies: -
    example: после Add узел имеет EndLine = 0
*)
procedure EndLine*(t: Tree; n: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  result := t.nodes[n].endLine;
  assert(result >= 0, 60);
  return result
end EndLine;

(*@ purpose: Задать последнюю строку узла n.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    pre 22: line >= 0
    post 60: EndLine(t, n) = line
    modifies: t^
    example: SetEndLine(t, n, 9): EndLine(t, n) = 9
*)
procedure SetEndLine*(t: Tree; n, line: integer);
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  assert(line >= 0, 22);
  t.nodes[n].endLine := line;
  assert(EndLine(t, n) = line, 60);
  assert(Valid(t), 100)
end SetEndLine;

(*@ purpose: Задать номер строки узла n.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    pre 22: (s = NoStr) or (s >= 0) & (s < StringCount(t))
    post 60: Str(t, n) = s
    modifies: t^
    example: SetStr(t, n, AddString(t, "x")): Str(t, n) = 0
*)
procedure SetStr*(t: Tree; n, s: integer);
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  assert((s = NoStr) or (s >= 0) & (s < StringCount(t)), 22);
  t.nodes[n].str := s;
  assert(Str(t, n) = s, 60);
  assert(Valid(t), 100)
end SetStr;

(*@ purpose: Задать дочерний узел номер slot узла n; дочерний создан раньше родителя.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    pre 22: (slot >= 0) & (slot < Children)
    pre 23: (c >= NoNode) & (c < n)
    post 60: Child(t, n, slot) = c
    modifies: t^
    example: SetChild(t, parent, 0, child): Child(t, parent, 0) = child
*)
procedure SetChild*(t: Tree; n, slot, c: integer);
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  assert((slot >= 0) & (slot < Children), 22);
  assert((c >= NoNode) & (c < n), 23);
  t.nodes[n].c[slot] := c;
  assert(Child(t, n, slot) = c, 60);
  assert(Valid(t), 100)
end SetChild;

(*@ purpose: Задать следующий узел списка после n; следующий создан позже.
    pre 20: t # nil
    pre 21: IsNode(t, n)
    pre 22: (m = NoNode) or (m > n) & (m < Count(t))
    post 60: Next(t, n) = m
    modifies: t^
    example: SetNext(t, a, b) при a < b: Next(t, a) = b
*)
procedure SetNext*(t: Tree; n, m: integer);
begin
  assert(t # nil, 20);
  assert(IsNode(t, n), 21);
  assert((m = NoNode) or (m > n) & (m < Count(t)), 22);
  t.nodes[n].next := m;
  assert(Next(t, n) = m, 60);
  assert(Valid(t), 100)
end SetNext;

(*@ purpose: В пул можно добавить строку s.
    pre 20: t # nil
    pre 21: Strings.Length(s) < len(s)
    post -: result = (занятый объём + Strings.Length(s) + 1 <= MaxStringBytes)
    modifies: -
    example: CanAddString(New(), "x") = true
*)
procedure CanAddString*(t: Tree; s: array of char): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert(Strings.Length(s) < len(s), 21);
  result := t.nchars + Strings.Length(s) + 1 <= MaxStringBytes;
  return result
end CanAddString;

(*@ purpose: Длина строки номер i.
    pre 20: t # nil
    pre 21: (i >= 0) & (i < StringCount(t))
    post 60: result >= 0
    modifies: -
    example: после AddString(t, "abc") вернувшего i: StringLength(t, i) = 3
*)
procedure StringLength*(t: Tree; i: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((i >= 0) & (i < StringCount(t)), 21);
  if i + 1 < t.ns then result := t.offs[i + 1] - t.offs[i] - 1
  else result := t.nchars - t.offs[i] - 1
  end;
  assert(result >= 0, 60);
  return result
end StringLength;

(*@ purpose: Добавить строку s в пул; возвращает её номер.
    pre 20: t # nil
    pre 21: Strings.Length(s) < len(s)
    pre 22: CanAddString(t, s)
    old oldCount: StringCount(t)
    post 60: result = oldCount
    post 61: StringCount(t) = oldCount + 1
    post 62: StringLength(t, result) = Strings.Length(s)
    post -: остальные строки не изменились
    modifies: t^
    example: AddString(New(), "abc") = 0
*)
procedure AddString*(t: Tree; s: array of char): integer;
  var result, oldCount, slen, k: integer;
begin
  assert(t # nil, 20);
  assert(Strings.Length(s) < len(s), 21);
  assert(CanAddString(t, s), 22);
  oldCount := StringCount(t);
  slen := Strings.Length(s);
  if t.nchars + slen + 1 > len(t.chars^) then GrowChars(t, t.nchars + slen + 1) end;
  if t.ns >= len(t.offs^) then GrowOffs(t) end;
  for k := 0 to slen do t.chars[t.nchars + k] := s[k] end;
  t.offs[t.ns] := t.nchars;
  t.nchars := t.nchars + slen + 1;
  result := t.ns; inc(t.ns);
  assert(result = oldCount, 60);
  assert(StringCount(t) = oldCount + 1, 61);
  assert(StringLength(t, result) = Strings.Length(s), 62);
  assert(Valid(t), 100);
  return result
end AddString;

(*@ purpose: Скопировать строку номер i в s.
    pre 20: t # nil
    pre 21: (i >= 0) & (i < StringCount(t))
    pre 22: len(s) > StringLength(t, i)
    post 60: Strings.Length(s) = StringLength(t, i)
    modifies: s
    example: после AddString(t, "abc") вернувшего i: GetString(t, i, s) даёт s = "abc"
*)
procedure GetString*(t: Tree; i: integer; var s: array of char);
  var slen, j: integer;
begin
  assert(t # nil, 20);
  assert((i >= 0) & (i < StringCount(t)), 21);
  assert(len(s) > StringLength(t, i), 22);
  slen := StringLength(t, i);
  j := 0;
  (*@ invariant -: s[0..j) -- первые j знаков строки i
      variant: slen - j
  *)
  while j < slen do s[j] := t.chars[t.offs[i] + j]; inc(j) end;
  s[slen] := 0X;
  assert(Strings.Length(s) = StringLength(t, i), 60)
end GetString;

end Ast.
