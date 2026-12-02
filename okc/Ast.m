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
     NModule: str имя; val номер строки имени после END (или NoStr);
       c0 импорт; c1 описания; c2 тело; c3 заголовочная аннотация.
     NImport: str имя.
     NConstDecl: str имя; val 1 если экспорт; c0 выражение.
     NTypeDecl: str имя; val 1 если экспорт; c0 тип.
     NVarDecl: str имя; val 1 если экспорт; c0 тип.
     NProcDecl: str имя; val 1 если экспорт; c0 параметры; c1 тип результата;
       c2 локальные описания; c3 тело.
     NForward: как NProcDecl, но c2 и c3 пусты.
     NParam: str имя; val 1 если VAR; c0 тип.
     NAnnot: str текст аннотации; позиция -- позиция лексемы. Стоит в списках описаний
       и операторов перед тем, к чему относится, у модуля -- в c3.
     NArrayType: c0 длины (список выражений, пусто у открытого массива); c1 элемент.
     NRecordType: c0 поля (список NField).
     NField: str имя; val 1 если экспорт; c0 тип.
     NPointerType: c0 базовый тип.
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
     NIf: c0 условие; c1 оператор then; c2 ветвь else (ELSIF -- вложенный NIf в ней).
     NCase: c0 выражение; c1 варианты (список NArm); c2 ветвь else.
     NArm: c0 метки (список NRange); c1 операторы.
     NRange: c0 значение или нижняя граница; c1 верхняя граница или пусто.
     NWhile: c0 условие; c1 тело.
     NRepeat: c0 тело; c1 условие.
     NFor: str переменная; c0 начало; c1 конец; c2 шаг или пусто; c3 тело.
     NReturn: c0 выражение или пусто.
*)
MODULE Ast;

IMPORT Strings;

CONST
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
  MaxKind* = 38;

  Children* = 4;               (* число дочерних ссылок узла *)

TYPE
  Tree* = POINTER TO TreeDesc;
  Node = RECORD
    kind, line, col, next, str: INTEGER;
    c: ARRAY Children OF INTEGER;
    val: LONGINT
  END;
  Nodes = POINTER TO ARRAY OF Node;
  Chars = POINTER TO ARRAY OF CHAR;
  Offsets = POINTER TO ARRAY OF INTEGER;
  TreeDesc = RECORD
    n: INTEGER;               (* число занятых номеров, включая нулевой: nodes[0..n) *)
    nodes: Nodes;
    ns: INTEGER;              (* число строк: offs[0..ns) *)
    offs: Offsets;            (* начало строки в chars *)
    chars: Chars;
    nchars: INTEGER           (* занято в chars *)
  END;

(*@ purpose: Инвариант типа: пулы существуют и счётчики в пределах.
    modifies: -
*)
PROCEDURE Valid(t: Tree): BOOLEAN;
BEGIN
  RETURN (t # NIL) & (t.nodes # NIL) & (t.offs # NIL) & (t.chars # NIL)
    & (t.n >= 1) & (t.n <= MaxNodes) & (t.n <= LEN(t.nodes^))
    & (t.ns >= 0) & (t.ns <= LEN(t.offs^))
    & (t.nchars >= 0) & (t.nchars <= MaxStringBytes) & (t.nchars <= LEN(t.chars^))
END Valid;

CONST
  InitNodes = 256;
  InitStrings = 64;
  InitChars = 4096;

(*@ purpose: Увеличить ёмкость пула узлов вдвое, но не выше MaxNodes.
    pre 20: Valid(t)
    pre 21: t.n >= LEN(t.nodes^)
    pre 22: t.n < MaxNodes
    post 60: LEN(t.nodes^) > t.n
    modifies: t^
*)
PROCEDURE GrowNodes(t: Tree);
  VAR bigger: Nodes; cap, i: INTEGER;
BEGIN
  ASSERT(Valid(t), 20);
  ASSERT(t.n >= LEN(t.nodes^), 21);
  ASSERT(t.n < MaxNodes, 22);
  cap := 2 * LEN(t.nodes^);
  IF cap > MaxNodes THEN cap := MaxNodes END;
  NEW(bigger, cap);
  i := 0;
  (*@ invariant -: bigger[0..i) -- копия nodes[0..i)
      variant: t.n - i
  *)
  WHILE i < t.n DO bigger[i] := t.nodes[i]; INC(i) END;
  t.nodes := bigger;
  ASSERT(LEN(t.nodes^) > t.n, 60)
END GrowNodes;

(*@ purpose: Увеличить ёмкость таблицы начал строк вдвое.
    pre 20: Valid(t)
    pre 21: t.ns >= LEN(t.offs^)
    post 60: LEN(t.offs^) > t.ns
    modifies: t^
*)
PROCEDURE GrowOffs(t: Tree);
  VAR bigger: Offsets; i: INTEGER;
BEGIN
  ASSERT(Valid(t), 20);
  ASSERT(t.ns >= LEN(t.offs^), 21);
  NEW(bigger, 2 * LEN(t.offs^));
  i := 0;
  (*@ invariant -: bigger[0..i) -- копия offs[0..i)
      variant: t.ns - i
  *)
  WHILE i < t.ns DO bigger[i] := t.offs[i]; INC(i) END;
  t.offs := bigger;
  ASSERT(LEN(t.offs^) > t.ns, 60)
END GrowOffs;

(*@ purpose: Увеличить буфер знаков, чтобы поместилось need байтов, но не выше MaxStringBytes.
    pre 20: Valid(t)
    pre 21: (need >= t.nchars) & (need <= MaxStringBytes)
    post 60: LEN(t.chars^) >= need
    modifies: t^
*)
PROCEDURE GrowChars(t: Tree; need: INTEGER);
  VAR bigger: Chars; cap, i: INTEGER;
BEGIN
  ASSERT(Valid(t), 20);
  ASSERT((need >= t.nchars) & (need <= MaxStringBytes), 21);
  cap := LEN(t.chars^);
  (*@ invariant -: cap -- степень удвоения исходной ёмкости, не выше MaxStringBytes
      variant: MaxStringBytes - cap
  *)
  WHILE (cap < need) & (cap < MaxStringBytes) DO
    IF cap > MaxStringBytes DIV 2 THEN cap := MaxStringBytes ELSE cap := 2 * cap END
  END;
  NEW(bigger, cap);
  i := 0;
  (*@ invariant -: bigger[0..i) -- копия chars[0..i)
      variant: t.nchars - i
  *)
  WHILE i < t.nchars DO bigger[i] := t.chars[i]; INC(i) END;
  t.chars := bigger;
  ASSERT(LEN(t.chars^) >= need, 60)
END GrowChars;

(*@ purpose: Создать пустое дерево: только зарезервированный нулевой узел, строк нет.
    post 60: result # NIL
    post 61: (Count(result) = 1) & (StringCount(result) = 0)
    modifies: -
    example: Count(New()) = 1
*)
PROCEDURE New*(): Tree;
  VAR result: Tree;
BEGIN
  NEW(result);
  NEW(result.nodes, InitNodes); NEW(result.offs, InitStrings); NEW(result.chars, InitChars);
  result.n := 1; result.ns := 0; result.nchars := 0;
  result.nodes[0].kind := 0; result.nodes[0].line := 1; result.nodes[0].col := 1;
  ASSERT(result # NIL, 60);
  ASSERT((Count(result) = 1) & (StringCount(result) = 0), 61);
  ASSERT(Valid(result), 100);
  RETURN result
END New;

(*@ purpose: Следующий свободный номер узла; настоящие узлы -- 1 .. Count - 1.
    pre 20: t # NIL
    post 60: (result >= 1) & (result <= MaxNodes)
    modifies: -
    example: Count(New()) = 1
*)
PROCEDURE Count*(t: Tree): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  result := t.n;
  ASSERT((result >= 1) & (result <= MaxNodes), 60);
  RETURN result
END Count;

(*@ purpose: Пул узлов заполнен, Add недопустим.
    pre 20: t # NIL
    post 60: result = (Count(t) >= MaxNodes)
    modifies: -
    example: Full(New()) = FALSE
*)
PROCEDURE Full*(t: Tree): BOOLEAN;
  VAR result: BOOLEAN;
BEGIN
  ASSERT(t # NIL, 20);
  result := t.n >= MaxNodes;
  ASSERT(result = (Count(t) >= MaxNodes), 60);
  RETURN result
END Full;

(*@ purpose: n -- номер существующего узла.
    pre 20: t # NIL
    post 60: result = ((n >= 1) & (n < Count(t)))
    modifies: -
    example: IsNode(New(), 0) = FALSE
*)
PROCEDURE IsNode*(t: Tree; n: INTEGER): BOOLEAN;
  VAR result: BOOLEAN;
BEGIN
  ASSERT(t # NIL, 20);
  result := (n >= 1) & (n < t.n);
  ASSERT(result = ((n >= 1) & (n < Count(t))), 60);
  RETURN result
END IsNode;

(*@ purpose: Вид узла n.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    post 60: (result >= 1) & (result <= MaxKind)
    modifies: -
    example: после Add(t, NNil, 1, 1) вернувшего n: Kind(t, n) = NNil
*)
PROCEDURE Kind*(t: Tree; n: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  result := t.nodes[n].kind;
  ASSERT((result >= 1) & (result <= MaxKind), 60);
  RETURN result
END Kind;

(*@ purpose: Строка узла n.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    post 60: result >= 1
    modifies: -
    example: после Add(t, NNil, 3, 5) вернувшего n: Line(t, n) = 3
*)
PROCEDURE Line*(t: Tree; n: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  result := t.nodes[n].line;
  ASSERT(result >= 1, 60);
  RETURN result
END Line;

(*@ purpose: Столбец узла n.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    post 60: result >= 1
    modifies: -
    example: после Add(t, NNil, 3, 5) вернувшего n: Col(t, n) = 5
*)
PROCEDURE Col*(t: Tree; n: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  result := t.nodes[n].col;
  ASSERT(result >= 1, 60);
  RETURN result
END Col;

(*@ purpose: Число val узла n.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    modifies: -
    example: у только что добавленного узла Val = 0
*)
PROCEDURE Val*(t: Tree; n: INTEGER): LONGINT;
  VAR result: LONGINT;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  result := t.nodes[n].val;
  RETURN result
END Val;

(*@ purpose: Номер строки узла n в пуле строк или NoStr.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    post 60: (result = NoStr) OR (result >= 0) & (result < StringCount(t))
    modifies: -
    example: у только что добавленного узла Str = NoStr
*)
PROCEDURE Str*(t: Tree; n: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  result := t.nodes[n].str;
  ASSERT((result = NoStr) OR (result >= 0) & (result < StringCount(t)), 60);
  RETURN result
END Str;

(*@ purpose: Следующий узел списка после n или NoNode.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    post 60: (result = NoNode) OR (result > n) & (result < Count(t))
    modifies: -
    example: у только что добавленного узла Next = NoNode
*)
PROCEDURE Next*(t: Tree; n: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  result := t.nodes[n].next;
  ASSERT((result = NoNode) OR (result > n) & (result < Count(t)), 60);
  RETURN result
END Next;

(*@ purpose: Дочерний узел номер slot узла n или NoNode.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    pre 22: (slot >= 0) & (slot < Children)
    post 60: (result = NoNode) OR (result >= 1) & (result < n)
    modifies: -
    example: у только что добавленного узла Child(t, n, 0) = NoNode
*)
PROCEDURE Child*(t: Tree; n, slot: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  ASSERT((slot >= 0) & (slot < Children), 22);
  result := t.nodes[n].c[slot];
  ASSERT((result = NoNode) OR (result >= 1) & (result < n), 60);
  RETURN result
END Child;

(*@ purpose: Добавить узел вида kind; все ссылки пусты, val = 0.
    pre 20: t # NIL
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
PROCEDURE Add*(t: Tree; kind, line, col: INTEGER): INTEGER;
  VAR result, oldCount, k: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(~Full(t), 21);
  ASSERT((kind >= 1) & (kind <= MaxKind), 22);
  ASSERT((line >= 1) & (col >= 1), 23);
  oldCount := Count(t);
  IF t.n >= LEN(t.nodes^) THEN GrowNodes(t) END;
  result := t.n;
  t.nodes[result].kind := kind; t.nodes[result].line := line; t.nodes[result].col := col;
  t.nodes[result].next := NoNode; t.nodes[result].str := NoStr; t.nodes[result].val := 0;
  FOR k := 0 TO Children - 1 DO t.nodes[result].c[k] := NoNode END;
  INC(t.n);
  ASSERT(result = oldCount, 60);
  ASSERT(Count(t) = oldCount + 1, 61);
  ASSERT((Kind(t, result) = kind) & (Line(t, result) = line) & (Col(t, result) = col), 62);
  ASSERT((Str(t, result) = NoStr) & (Next(t, result) = NoNode) & (Val(t, result) = 0), 63);
  ASSERT(Valid(t), 100);
  RETURN result
END Add;

(*@ purpose: Задать число val узла n.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    post 60: Val(t, n) = v
    modifies: t^
    example: SetVal(t, n, 42): Val(t, n) = 42
*)
PROCEDURE SetVal*(t: Tree; n: INTEGER; v: LONGINT);
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  t.nodes[n].val := v;
  ASSERT(Val(t, n) = v, 60);
  ASSERT(Valid(t), 100)
END SetVal;

(*@ purpose: Задать номер строки узла n.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    pre 22: (s = NoStr) OR (s >= 0) & (s < StringCount(t))
    post 60: Str(t, n) = s
    modifies: t^
    example: SetStr(t, n, AddString(t, "x")): Str(t, n) = 0
*)
PROCEDURE SetStr*(t: Tree; n, s: INTEGER);
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  ASSERT((s = NoStr) OR (s >= 0) & (s < StringCount(t)), 22);
  t.nodes[n].str := s;
  ASSERT(Str(t, n) = s, 60);
  ASSERT(Valid(t), 100)
END SetStr;

(*@ purpose: Задать дочерний узел номер slot узла n; дочерний создан раньше родителя.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    pre 22: (slot >= 0) & (slot < Children)
    pre 23: (c >= NoNode) & (c < n)
    post 60: Child(t, n, slot) = c
    modifies: t^
    example: SetChild(t, parent, 0, child): Child(t, parent, 0) = child
*)
PROCEDURE SetChild*(t: Tree; n, slot, c: INTEGER);
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  ASSERT((slot >= 0) & (slot < Children), 22);
  ASSERT((c >= NoNode) & (c < n), 23);
  t.nodes[n].c[slot] := c;
  ASSERT(Child(t, n, slot) = c, 60);
  ASSERT(Valid(t), 100)
END SetChild;

(*@ purpose: Задать следующий узел списка после n; следующий создан позже.
    pre 20: t # NIL
    pre 21: IsNode(t, n)
    pre 22: (m = NoNode) OR (m > n) & (m < Count(t))
    post 60: Next(t, n) = m
    modifies: t^
    example: SetNext(t, a, b) при a < b: Next(t, a) = b
*)
PROCEDURE SetNext*(t: Tree; n, m: INTEGER);
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(IsNode(t, n), 21);
  ASSERT((m = NoNode) OR (m > n) & (m < Count(t)), 22);
  t.nodes[n].next := m;
  ASSERT(Next(t, n) = m, 60);
  ASSERT(Valid(t), 100)
END SetNext;

(*@ purpose: Число строк в пуле.
    pre 20: t # NIL
    post 60: result >= 0
    modifies: -
    example: StringCount(New()) = 0
*)
PROCEDURE StringCount*(t: Tree): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  result := t.ns;
  ASSERT(result >= 0, 60);
  RETURN result
END StringCount;

(*@ purpose: В пул можно добавить строку s.
    pre 20: t # NIL
    pre 21: Strings.Length(s) < LEN(s)
    post -: result = (занятый объём + Strings.Length(s) + 1 <= MaxStringBytes)
    modifies: -
    example: CanAddString(New(), "x") = TRUE
*)
PROCEDURE CanAddString*(t: Tree; s: ARRAY OF CHAR): BOOLEAN;
  VAR result: BOOLEAN;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(Strings.Length(s) < LEN(s), 21);
  result := t.nchars + Strings.Length(s) + 1 <= MaxStringBytes;
  RETURN result
END CanAddString;

(*@ purpose: Длина строки номер i.
    pre 20: t # NIL
    pre 21: (i >= 0) & (i < StringCount(t))
    post 60: result >= 0
    modifies: -
    example: после AddString(t, "abc") вернувшего i: StringLength(t, i) = 3
*)
PROCEDURE StringLength*(t: Tree; i: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT((i >= 0) & (i < StringCount(t)), 21);
  IF i + 1 < t.ns THEN result := t.offs[i + 1] - t.offs[i] - 1
  ELSE result := t.nchars - t.offs[i] - 1
  END;
  ASSERT(result >= 0, 60);
  RETURN result
END StringLength;

(*@ purpose: Добавить строку s в пул; возвращает её номер.
    pre 20: t # NIL
    pre 21: Strings.Length(s) < LEN(s)
    pre 22: CanAddString(t, s)
    old oldCount: StringCount(t)
    post 60: result = oldCount
    post 61: StringCount(t) = oldCount + 1
    post 62: StringLength(t, result) = Strings.Length(s)
    post -: остальные строки не изменились
    modifies: t^
    example: AddString(New(), "abc") = 0
*)
PROCEDURE AddString*(t: Tree; s: ARRAY OF CHAR): INTEGER;
  VAR result, oldCount, len, k: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(Strings.Length(s) < LEN(s), 21);
  ASSERT(CanAddString(t, s), 22);
  oldCount := StringCount(t);
  len := Strings.Length(s);
  IF t.nchars + len + 1 > LEN(t.chars^) THEN GrowChars(t, t.nchars + len + 1) END;
  IF t.ns >= LEN(t.offs^) THEN GrowOffs(t) END;
  FOR k := 0 TO len DO t.chars[t.nchars + k] := s[k] END;
  t.offs[t.ns] := t.nchars;
  t.nchars := t.nchars + len + 1;
  result := t.ns; INC(t.ns);
  ASSERT(result = oldCount, 60);
  ASSERT(StringCount(t) = oldCount + 1, 61);
  ASSERT(StringLength(t, result) = Strings.Length(s), 62);
  ASSERT(Valid(t), 100);
  RETURN result
END AddString;

(*@ purpose: Скопировать строку номер i в s.
    pre 20: t # NIL
    pre 21: (i >= 0) & (i < StringCount(t))
    pre 22: LEN(s) > StringLength(t, i)
    post 60: Strings.Length(s) = StringLength(t, i)
    modifies: s
    example: после AddString(t, "abc") вернувшего i: GetString(t, i, s) даёт s = "abc"
*)
PROCEDURE GetString*(t: Tree; i: INTEGER; VAR s: ARRAY OF CHAR);
  VAR len, j: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT((i >= 0) & (i < StringCount(t)), 21);
  ASSERT(LEN(s) > StringLength(t, i), 22);
  len := StringLength(t, i);
  j := 0;
  (*@ invariant -: s[0..j) -- первые j знаков строки i
      variant: len - j
  *)
  WHILE j < len DO s[j] := t.chars[t.offs[i] + j]; INC(j) END;
  s[len] := 0X;
  ASSERT(Strings.Length(s) = StringLength(t, i), 60)
END GetString;

END Ast.
