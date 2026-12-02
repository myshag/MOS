(*@ module: PState
    kind: adt
    purpose: Состояние разбора: поток лексем без аннотаций, первая ошибка и создание узлов.
    invariant 100: Valid
    note: После первой ошибки разбор прекращается: Failed(p) истинно, Kind(p) = Scan.Eof,
      Next ничего не делает, Mk возвращает NoNode. Аннотации из потока не выдаются, а
      накапливаются и забираются процедурой TakeAnnots там, где они допустимы.
      Ошибочная лексема сканера (Scan.Illegal) тоже останавливает разбор; её диагностику
      уже добавил сканер.
*)
MODULE PState;

IMPORT Ast, Diag, Scan, Strings;

CONST
  MaxPending* = 16;       (* аннотаций, ожидающих TakeAnnots *)
  Limit* = 536870911;     (* MAX(INTEGER) DIV 4: запас для счётчиков и позиций *)

TYPE
  Parser* = POINTER TO ParserDesc;
  Pending = RECORD str, line, col: INTEGER END;
  ParserDesc = RECORD
    sc: Scan.Scanner;
    t: Ast.Tree;
    d: Diag.List;
    failed: BOOLEAN;
    np: INTEGER;                           (* ожидающие аннотации pend[0..np) *)
    pend: ARRAY MaxPending OF Pending;
    lex: ARRAY Scan.MaxLexeme OF CHAR      (* буфер текста лексемы *)
  END;

(*@ purpose: Инвариант типа: части на месте, счётчик аннотаций в пределах.
    modifies: -
*)
PROCEDURE Valid(p: Parser): BOOLEAN;
BEGIN
  RETURN (p # NIL) & (p.sc # NIL) & (p.t # NIL) & (p.d # NIL)
    & (p.np >= 0) & (p.np <= MaxPending)
END Valid;

(*@ purpose: Дерево, в которое разбор добавляет узлы.
    pre 20: p # NIL
    post 60: result # NIL
    modifies: -
    example: Tree(New(" x", t, d)) = t
*)
PROCEDURE Tree*(p: Parser): Ast.Tree;
  VAR result: Ast.Tree;
BEGIN
  ASSERT(p # NIL, 20);
  result := p.t;
  ASSERT(result # NIL, 60);
  RETURN result
END Tree;

(*@ purpose: Разбор остановлен: найдена ошибка.
    pre 20: p # NIL
    modifies: -
    example: Failed(New(" x", t, d)) = FALSE
*)
PROCEDURE Failed*(p: Parser): BOOLEAN;
  VAR result: BOOLEAN;
BEGIN
  ASSERT(p # NIL, 20);
  result := p.failed;
  RETURN result
END Failed;

(*@ purpose: Вид текущей лексемы; после ошибки -- Scan.Eof. Аннотации не выдаются.
    pre 20: p # NIL
    post 60: (result >= Scan.Eof) & (result <= Scan.MaxKind)
    post 61: (result # Scan.Annotation) & (result # Scan.Illegal)
    post 62: ~Failed(p) OR (result = Scan.Eof)
    modifies: -
    example: для текста " x": Kind(p) = Scan.Ident
*)
PROCEDURE Kind*(p: Parser): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  IF p.failed THEN result := Scan.Eof ELSE result := Scan.Kind(p.sc) END;
  ASSERT((result >= Scan.Eof) & (result <= Scan.MaxKind), 60);
  ASSERT((result # Scan.Annotation) & (result # Scan.Illegal), 61);
  ASSERT(~Failed(p) OR (result = Scan.Eof), 62);
  RETURN result
END Kind;

(*@ purpose: Строка начала текущей лексемы.
    pre 20: p # NIL
    post 60: result >= 1
    modifies: -
    example: для текста "a`  b" после одного Next: Line(p) = 2
*)
PROCEDURE Line*(p: Parser): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  result := Scan.Line(p.sc);
  ASSERT(result >= 1, 60);
  RETURN result
END Line;

(*@ purpose: Столбец начала текущей лексемы.
    pre 20: p # NIL
    post 60: result >= 1
    modifies: -
    example: для текста "a`  b" после одного Next: Col(p) = 3
*)
PROCEDURE Col*(p: Parser): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  result := Scan.Col(p.sc);
  ASSERT(result >= 1, 60);
  RETURN result
END Col;

(*@ purpose: Позиция в тексте: смещение текущей лексемы; после ошибки -- длина текста.
    pre 20: p # NIL
    post 60: result >= 0
    modifies: -
    example: для текста " x": Position(p) = 1
*)
PROCEDURE Position*(p: Parser): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  IF p.failed THEN result := Scan.Size(p.sc) ELSE result := Scan.Offset(p.sc) END;
  ASSERT(result >= 0, 60);
  RETURN result
END Position;

(*@ purpose: Сколько знаков текста осталось от текущей позиции; после ошибки -- 0.
    pre 20: p # NIL
    post 60: result >= 0
    post 61: ~Failed(p) OR (result = 0)
    post 62: (Kind(p) # Scan.Eof) OR (result = 0)
    modifies: -
    example: для текста " x": Remaining(p) = 1
*)
PROCEDURE Remaining*(p: Parser): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  result := Scan.Size(p.sc) - Position(p);
  ASSERT(result >= 0, 60);
  ASSERT(~Failed(p) OR (result = 0), 61);
  ASSERT((Kind(p) # Scan.Eof) OR (result = 0), 62);
  RETURN result
END Remaining;

(*@ purpose: Значение текущей лексемы Int или Char.
    pre 20: p # NIL
    pre 21: (Kind(p) = Scan.Int) OR (Kind(p) = Scan.Char)
    post 60: result >= 0
    modifies: -
    example: для текста " 0FFH": IntValue(p) = 255
*)
PROCEDURE IntValue*(p: Parser): LONGINT;
  VAR result: LONGINT;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT((Kind(p) = Scan.Int) OR (Kind(p) = Scan.Char), 21);
  result := Scan.IntValue(p.sc);
  ASSERT(result >= 0, 60);
  RETURN result
END IntValue;

(*@ purpose: Число отложенных аннотаций, ожидающих TakeAnnots.
    pre 20: p # NIL
    post 60: (result >= 0) & (result <= MaxPending)
    modifies: -
    example: для текста "(*@ kind: a *) x": PendingCount(p) = 1
*)
PROCEDURE PendingCount*(p: Parser): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  result := p.np;
  ASSERT((result >= 0) & (result <= MaxPending), 60);
  RETURN result
END PendingCount;

(*@ purpose: Остановить разбор с сообщением msg в позиции текущей лексемы.
      Повторный вызов и вызов после ошибки сканера ничего не добавляют в диагностики.
    pre 20: p # NIL
    post 60: Failed(p)
    post 61: Kind(p) = Scan.Eof
    modifies: p^
    example: Fail(p, "x expected"): Failed(p) = TRUE, Diag.Errors растёт на 1 при первом вызове
*)
PROCEDURE Fail*(p: Parser; msg: ARRAY OF CHAR);
BEGIN
  ASSERT(p # NIL, 20);
  IF ~p.failed THEN
    Diag.Add(p.d, Diag.Error, Scan.Line(p.sc), Scan.Col(p.sc), msg);
    p.failed := TRUE
  END;
  ASSERT(Failed(p), 60);
  ASSERT(Kind(p) = Scan.Eof, 61);
  ASSERT(Valid(p), 100)
END Fail;

(*@ purpose: Остановить разбор без сообщения (диагностика уже добавлена другим модулем).
    pre 20: Valid(p)
    post 60: p.failed
    modifies: p^
*)
PROCEDURE Stop(p: Parser);
BEGIN
  ASSERT(Valid(p), 20);
  p.failed := TRUE;
  ASSERT(p.failed, 60)
END Stop;

(*@ purpose: Запомнить текущую лексему-аннотацию; при нехватке места остановить разбор.
    pre 20: Valid(p)
    pre 21: ~p.failed & (Scan.Kind(p.sc) = Scan.Annotation)
    modifies: p^
*)
PROCEDURE StorePending(p: Parser);
  VAR str: INTEGER;
BEGIN
  ASSERT(Valid(p), 20);
  ASSERT(~p.failed & (Scan.Kind(p.sc) = Scan.Annotation), 21);
  IF p.np >= MaxPending THEN
    Fail(p, "too many annotations")
  ELSE
    Scan.GetLexeme(p.sc, p.lex);
    IF ~Ast.CanAddString(p.t, p.lex) THEN
      Fail(p, "too many strings")
    ELSE
      str := Ast.AddString(p.t, p.lex);
      p.pend[p.np].str := str;
      p.pend[p.np].line := Scan.Line(p.sc);
      p.pend[p.np].col := Scan.Col(p.sc);
      INC(p.np)
    END
  END
END StorePending;

(*@ purpose: Пропустить и запомнить аннотации с текущей лексемы; ошибочная лексема
      останавливает разбор.
    pre 20: Valid(p)
    modifies: p^
*)
PROCEDURE SkipAnnots(p: Parser);
BEGIN
  ASSERT(Valid(p), 20);
  (*@ invariant -: все пропущенные лексемы -- аннотации, они в очереди или разбор остановлен
      variant: Scan.Size(p.sc) - Scan.Offset(p.sc)
  *)
  WHILE ~p.failed & (Scan.Kind(p.sc) = Scan.Annotation) DO
    StorePending(p);
    IF ~p.failed THEN Scan.Next(p.sc, p.d) END
  END;
  IF Scan.Kind(p.sc) = Scan.Illegal THEN Stop(p) END
END SkipAnnots;

(*@ purpose: Перейти к следующей лексеме; аннотации пропускаются и запоминаются.
      На конце текста и после ошибки ничего не делает.
    pre 20: p # NIL
    old oldPos: Position(p)
    post 60: (Kind(p) = Scan.Eof) OR (Position(p) > oldPos)
    modifies: p^
    example: для текста "a b" после Next: текущая лексема b
*)
PROCEDURE Next*(p: Parser);
  VAR oldPos: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := Position(p);
  IF ~p.failed & (Scan.Kind(p.sc) # Scan.Eof) THEN
    Scan.Next(p.sc, p.d);
    SkipAnnots(p)
  END;
  ASSERT((Kind(p) = Scan.Eof) OR (Position(p) > oldPos), 60);
  ASSERT(Valid(p), 100)
END Next;

(*@ purpose: Если текущая лексема вида kind, перейти дальше и вернуть TRUE.
    pre 20: p # NIL
    pre 21: (kind > Scan.Eof) & (kind <= Scan.MaxKind)
    old oldKind: Kind(p)
    post 60: result = (oldKind = kind)
    modifies: p^
    example: для текста "a;": Accept(p, Scan.Ident) = TRUE, затем Accept(p, Scan.Ident) = FALSE
*)
PROCEDURE Accept*(p: Parser; kind: INTEGER): BOOLEAN;
  VAR result: BOOLEAN; oldKind: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT((kind > Scan.Eof) & (kind <= Scan.MaxKind), 21);
  oldKind := Kind(p);
  result := oldKind = kind;
  IF result THEN Next(p) END;
  ASSERT(result = (oldKind = kind), 60);
  ASSERT(Valid(p), 100);
  RETURN result
END Accept;

(*@ purpose: Принять лексему вида kind; иначе остановить разбор с сообщением msg.
    pre 20: p # NIL
    pre 21: (kind > Scan.Eof) & (kind <= Scan.MaxKind)
    old oldKind: Kind(p)
    post 60: Failed(p) OR (oldKind = kind)
    modifies: p^
    example: для текста ";": Expect(p, Scan.Comma, "comma expected"): Failed(p) = TRUE
*)
PROCEDURE Expect*(p: Parser; kind: INTEGER; msg: ARRAY OF CHAR);
  VAR oldKind: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT((kind > Scan.Eof) & (kind <= Scan.MaxKind), 21);
  oldKind := Kind(p);
  IF oldKind = kind THEN Next(p) ELSE Fail(p, msg) END;
  ASSERT(Failed(p) OR (oldKind = kind), 60);
  ASSERT(Valid(p), 100)
END Expect;

(*@ purpose: Добавить в пул строк текст текущей лексемы Ident, Real или String и вернуть
      его номер; если не удалось, остановить разбор и вернуть Ast.NoStr.
    pre 20: p # NIL
    pre 21: Failed(p) OR (Kind(p) = Scan.Ident) OR (Kind(p) = Scan.Real)
      OR (Kind(p) = Scan.String)
    post 60: (result = Ast.NoStr) = Failed(p)
    post 61: Failed(p) OR (result >= 0) & (result < Ast.StringCount(Tree(p)))
    modifies: p^
    example: для текста " foo": пул строк получает "foo", результат -- его номер
*)
PROCEDURE LexemeStr*(p: Parser): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(Failed(p) OR (Kind(p) = Scan.Ident) OR (Kind(p) = Scan.Real)
    OR (Kind(p) = Scan.String), 21);
  result := Ast.NoStr;
  IF ~p.failed THEN
    Scan.GetLexeme(p.sc, p.lex);
    IF Ast.CanAddString(p.t, p.lex) THEN
      result := Ast.AddString(p.t, p.lex)
    ELSE
      Fail(p, "too many strings")
    END
  END;
  ASSERT((result = Ast.NoStr) = Failed(p), 60);
  ASSERT(Failed(p) OR (result >= 0) & (result < Ast.StringCount(Tree(p))), 61);
  ASSERT(Valid(p), 100);
  RETURN result
END LexemeStr;

(*@ purpose: Создать узел вида kind в позиции (line, col); NoNode, если разбор остановлен
      или пул узлов заполнен (в этом случае разбор останавливается).
    pre 20: p # NIL
    pre 21: (kind >= 1) & (kind <= Ast.MaxKind)
    pre 22: (line >= 1) & (col >= 1)
    post 60: (result = Ast.NoNode) = Failed(p)
    post 61: (result = Ast.NoNode) OR (Ast.Kind(Tree(p), result) = kind)
    modifies: p^, Tree(p)^
    example: Mk(p, Ast.NNil, 1, 1) = 1 в новом дереве
*)
PROCEDURE Mk*(p: Parser; kind, line, col: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT((kind >= 1) & (kind <= Ast.MaxKind), 21);
  ASSERT((line >= 1) & (col >= 1), 22);
  result := Ast.NoNode;
  IF ~p.failed THEN
    IF Ast.Full(p.t) THEN Fail(p, "too many nodes")
    ELSE result := Ast.Add(p.t, kind, line, col)
    END
  END;
  ASSERT((result = Ast.NoNode) = Failed(p), 60);
  ASSERT((result = Ast.NoNode) OR (Ast.Kind(Tree(p), result) = kind), 61);
  ASSERT(Valid(p), 100);
  RETURN result
END Mk;

(*@ purpose: Присоединить узел n в конец списка (first, last); n = NoNode не меняет ничего.
    pre 20: p # NIL
    pre 21: (first = Ast.NoNode) = (last = Ast.NoNode)
    pre 22: (last = Ast.NoNode) OR Ast.IsNode(Tree(p), last)
    pre 23: (n = Ast.NoNode) OR Ast.IsNode(Tree(p), n) & (n > last)
    post 60: (n = Ast.NoNode) OR (last = n) & (first # Ast.NoNode)
    post 61: (n = Ast.NoNode) OR (Ast.Next(Tree(p), n) = Ast.NoNode)
    modifies: first, last, Tree(p)^
    example: Link(p, f, l, a); Link(p, f, l, b): f = a, Next(a) = b, l = b
*)
PROCEDURE Link*(p: Parser; VAR first, last: INTEGER; n: INTEGER);
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT((first = Ast.NoNode) = (last = Ast.NoNode), 21);
  ASSERT((last = Ast.NoNode) OR Ast.IsNode(Tree(p), last), 22);
  ASSERT((n = Ast.NoNode) OR Ast.IsNode(Tree(p), n) & (n > last), 23);
  IF n # Ast.NoNode THEN
    IF first = Ast.NoNode THEN first := n ELSE Ast.SetNext(p.t, last, n) END;
    last := n
  END;
  ASSERT((n = Ast.NoNode) OR (last = n) & (first # Ast.NoNode), 60);
  ASSERT((n = Ast.NoNode) OR (Ast.Next(Tree(p), n) = Ast.NoNode), 61)
END Link;

(*@ purpose: Создать узлы NAnnot для отложенных аннотаций, связать их в список
      (first, last) и очистить очередь.
    pre 20: p # NIL
    old oldPending: PendingCount(p)
    post 60: (first = Ast.NoNode) = (last = Ast.NoNode)
    post 61: PendingCount(p) = 0
    post 62: Failed(p) OR ((first = Ast.NoNode) = (oldPending = 0))
    post -: узлы идут в порядке текста; у каждого str -- текст аннотации, позиция -- лексемы
    modifies: p^, first, last, Tree(p)^
    example: для текста "(*@ kind: a *) x": TakeAnnots даёт список из одного узла NAnnot
*)
PROCEDURE TakeAnnots*(p: Parser; VAR first, last: INTEGER);
  VAR oldPending, i, n: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPending := PendingCount(p);
  first := Ast.NoNode; last := Ast.NoNode;
  i := 0;
  (*@ invariant -: узлы для pend[0..i) созданы и связаны в (first, last)
      variant: p.np - i
  *)
  WHILE i < p.np DO
    n := Mk(p, Ast.NAnnot, p.pend[i].line, p.pend[i].col);
    IF n # Ast.NoNode THEN Ast.SetStr(p.t, n, p.pend[i].str) END;
    Link(p, first, last, n);
    INC(i)
  END;
  p.np := 0;
  ASSERT((first = Ast.NoNode) = (last = Ast.NoNode), 60);
  ASSERT(PendingCount(p) = 0, 61);
  ASSERT(Failed(p) OR ((first = Ast.NoNode) = (oldPending = 0)), 62);
  ASSERT(Valid(p), 100)
END TakeAnnots;

(*@ purpose: Создать разбор текста src: прочитать первую лексему.
    pre 20: t # NIL
    pre 21: d # NIL
    pre 22: Strings.Length(src) < LEN(src)
    pre 23: Strings.Length(src) < Limit
    pre 24: Diag.Total(d) < Limit
    post 60: result # NIL
    post 61: Tree(result) = t
    post -: текущая лексема -- первая не аннотация; аннотации перед ней отложены
    modifies: d^
    example: New(" x", t, d): Kind = Scan.Ident, Failed = FALSE
    example: New("$", t, d): Failed = TRUE, Diag.Errors(d) = 1
*)
PROCEDURE New*(src: ARRAY OF CHAR; t: Ast.Tree; d: Diag.List): Parser;
  VAR result: Parser;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(d # NIL, 21);
  ASSERT(Strings.Length(src) < LEN(src), 22);
  ASSERT(Strings.Length(src) < Limit, 23);
  ASSERT(Diag.Total(d) < Limit, 24);
  NEW(result);
  result.t := t; result.d := d; result.failed := FALSE; result.np := 0;
  result.sc := Scan.New(src, d);
  SkipAnnots(result);
  ASSERT(result # NIL, 60);
  ASSERT(Tree(result) = t, 61);
  ASSERT(Valid(result), 100);
  RETURN result
END New;

END PState.
