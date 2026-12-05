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
module PState;

import Ast, Diag, Scan, Strings;

const
  MaxPending* = 16;       (* аннотаций, ожидающих TakeAnnots *)
  Limit* = 536870911;     (* max(integer) div 4: запас для счётчиков и позиций *)

type
  Parser* = pointer to ParserDesc;
  Pending = record str, line, col: integer end;
  ParserDesc = record
    sc: Scan.Scanner;
    t: Ast.Tree;
    d: Diag.List;
    failed: boolean;
    np: integer;                           (* ожидающие аннотации pend[0..np) *)
    pend: array MaxPending of Pending;
    lex: array Scan.MaxLexeme of char      (* буфер текста лексемы *)
  end;

(*@ purpose: Инвариант типа: части на месте, счётчик аннотаций в пределах.
    modifies: -
*)
procedure Valid(p: Parser): boolean;
begin
  return (p # nil) & (p.sc # nil) & (p.t # nil) & (p.d # nil)
    & (p.np >= 0) & (p.np <= MaxPending)
end Valid;

(*@ purpose: Дерево, в которое разбор добавляет узлы.
    pre 20: p # nil
    post 60: result # nil
    modifies: -
    example: Tree(New(" x", t, d)) = t
*)
procedure Tree*(p: Parser): Ast.Tree;
  var result: Ast.Tree;
begin
  assert(p # nil, 20);
  result := p.t;
  assert(result # nil, 60);
  return result
end Tree;

(*@ purpose: Разбор остановлен: найдена ошибка.
    pre 20: p # nil
    modifies: -
    example: Failed(New(" x", t, d)) = false
*)
procedure Failed*(p: Parser): boolean;
  var result: boolean;
begin
  assert(p # nil, 20);
  result := p.failed;
  return result
end Failed;

(*@ purpose: Вид текущей лексемы; после ошибки -- Scan.Eof. Аннотации не выдаются.
    pre 20: p # nil
    post 60: (result >= Scan.Eof) & (result <= Scan.MaxKind)
    post 61: (result # Scan.Annotation) & (result # Scan.Illegal)
    post 62: ~Failed(p) or (result = Scan.Eof)
    modifies: -
    example: для текста " x": Kind(p) = Scan.Ident
*)
procedure Kind*(p: Parser): integer;
  var result: integer;
begin
  assert(p # nil, 20);
  if p.failed then result := Scan.Eof else result := Scan.Kind(p.sc) end;
  assert((result >= Scan.Eof) & (result <= Scan.MaxKind), 60);
  assert((result # Scan.Annotation) & (result # Scan.Illegal), 61);
  assert(~Failed(p) or (result = Scan.Eof), 62);
  return result
end Kind;

(*@ purpose: Строка начала текущей лексемы.
    pre 20: p # nil
    post 60: result >= 1
    modifies: -
    example: для текста "a`  b" после одного Next: Line(p) = 2
*)
procedure Line*(p: Parser): integer;
  var result: integer;
begin
  assert(p # nil, 20);
  result := Scan.Line(p.sc);
  assert(result >= 1, 60);
  return result
end Line;

(*@ purpose: Столбец начала текущей лексемы.
    pre 20: p # nil
    post 60: result >= 1
    modifies: -
    example: для текста "a`  b" после одного Next: Col(p) = 3
*)
procedure Col*(p: Parser): integer;
  var result: integer;
begin
  assert(p # nil, 20);
  result := Scan.Col(p.sc);
  assert(result >= 1, 60);
  return result
end Col;

(*@ purpose: Позиция в тексте: смещение текущей лексемы; после ошибки -- длина текста.
    pre 20: p # nil
    post 60: result >= 0
    modifies: -
    example: для текста " x": Position(p) = 1
*)
procedure Position*(p: Parser): integer;
  var result: integer;
begin
  assert(p # nil, 20);
  if p.failed then result := Scan.Size(p.sc) else result := Scan.Offset(p.sc) end;
  assert(result >= 0, 60);
  return result
end Position;

(*@ purpose: Сколько знаков текста осталось от текущей позиции; после ошибки -- 0.
    pre 20: p # nil
    post 60: result >= 0
    post 61: ~Failed(p) or (result = 0)
    post 62: (Kind(p) # Scan.Eof) or (result = 0)
    modifies: -
    example: для текста " x": Remaining(p) = 1
*)
procedure Remaining*(p: Parser): integer;
  var result: integer;
begin
  assert(p # nil, 20);
  result := Scan.Size(p.sc) - Position(p);
  assert(result >= 0, 60);
  assert(~Failed(p) or (result = 0), 61);
  assert((Kind(p) # Scan.Eof) or (result = 0), 62);
  return result
end Remaining;

(*@ purpose: Значение текущей лексемы Int или Char.
    pre 20: p # nil
    pre 21: (Kind(p) = Scan.Int) or (Kind(p) = Scan.Char)
    post 60: (result >= 0) or (Kind(p) = Scan.Int)
    modifies: -
    example: для текста " 0FFH": IntValue(p) = 255; для "0FFFFFFFFFFFFFFFFH": -1
*)
procedure IntValue*(p: Parser): longint;
  var result: longint;
begin
  assert(p # nil, 20);
  assert((Kind(p) = Scan.Int) or (Kind(p) = Scan.Char), 21);
  result := Scan.IntValue(p.sc);
  assert((result >= 0) or (Kind(p) = Scan.Int), 60);
  return result
end IntValue;

(*@ purpose: Число отложенных аннотаций, ожидающих TakeAnnots.
    pre 20: p # nil
    post 60: (result >= 0) & (result <= MaxPending)
    modifies: -
    example: для текста из одной аннотации и слова x: PendingCount(p) = 1
*)
procedure PendingCount*(p: Parser): integer;
  var result: integer;
begin
  assert(p # nil, 20);
  result := p.np;
  assert((result >= 0) & (result <= MaxPending), 60);
  return result
end PendingCount;

(*@ purpose: Остановить разбор с сообщением msg в позиции текущей лексемы.
      Повторный вызов и вызов после ошибки сканера ничего не добавляют в диагностики.
    pre 20: p # nil
    post 60: Failed(p)
    post 61: Kind(p) = Scan.Eof
    modifies: p^
    example: Fail(p, "x expected"): Failed(p) = true, Diag.Errors растёт на 1 при первом вызове
*)
procedure Fail*(p: Parser; msg: array of char);
begin
  assert(p # nil, 20);
  if ~p.failed then
    Diag.Add(p.d, Diag.Error, Scan.Line(p.sc), Scan.Col(p.sc), msg);
    p.failed := true
  end;
  assert(Failed(p), 60);
  assert(Kind(p) = Scan.Eof, 61);
  assert(Valid(p), 100)
end Fail;

(*@ purpose: Остановить разбор без сообщения (диагностика уже добавлена другим модулем).
    pre 20: Valid(p)
    post 60: p.failed
    modifies: p^
*)
procedure Stop(p: Parser);
begin
  assert(Valid(p), 20);
  p.failed := true;
  assert(p.failed, 60)
end Stop;

(*@ purpose: Запомнить текущую лексему-аннотацию; при нехватке места остановить разбор.
    pre 20: Valid(p)
    pre 21: ~p.failed & (Scan.Kind(p.sc) = Scan.Annotation)
    modifies: p^
*)
procedure StorePending(p: Parser);
  var str: integer;
begin
  assert(Valid(p), 20);
  assert(~p.failed & (Scan.Kind(p.sc) = Scan.Annotation), 21);
  if p.np >= MaxPending then
    Fail(p, "too many annotations")
  else
    Scan.GetLexeme(p.sc, p.lex);
    if ~Ast.CanAddString(p.t, p.lex) then
      Fail(p, "too many strings")
    else
      str := Ast.AddString(p.t, p.lex);
      p.pend[p.np].str := str;
      p.pend[p.np].line := Scan.Line(p.sc);
      p.pend[p.np].col := Scan.Col(p.sc);
      inc(p.np)
    end
  end
end StorePending;

(*@ purpose: Пропустить и запомнить аннотации с текущей лексемы; ошибочная лексема
      останавливает разбор.
    pre 20: Valid(p)
    modifies: p^
*)
procedure SkipAnnots(p: Parser);
begin
  assert(Valid(p), 20);
  (*@ invariant -: все пропущенные лексемы -- аннотации, они в очереди или разбор остановлен
      variant: Scan.Size(p.sc) - Scan.Offset(p.sc)
  *)
  while ~p.failed & (Scan.Kind(p.sc) = Scan.Annotation) do
    StorePending(p);
    if ~p.failed then Scan.Next(p.sc, p.d) end
  end;
  if Scan.Kind(p.sc) = Scan.Illegal then Stop(p) end
end SkipAnnots;

(*@ purpose: Перейти к следующей лексеме; аннотации пропускаются и запоминаются.
      На конце текста и после ошибки ничего не делает. Если перед текущей лексемой остались
      не забранные (TakeAnnots) аннотации, она не начало элемента списка: аннотация стоит в
      недопустимом месте -- ошибка "annotation is not allowed here", разбор останавливается.
    pre 20: p # nil
    old oldPos: Position(p)
    post 60: (Kind(p) = Scan.Eof) or (Position(p) > oldPos)
    modifies: p^
    example: для текста "a b" после Next: текущая лексема b
*)
procedure Next*(p: Parser);
  var oldPos: integer;
begin
  assert(p # nil, 20);
  oldPos := Position(p);
  if ~p.failed & (p.np > 0) then
    Diag.Add(p.d, Diag.Error, p.pend[0].line, p.pend[0].col, "annotation is not allowed here");
    p.np := 0; Stop(p)
  elsif ~p.failed & (Scan.Kind(p.sc) # Scan.Eof) then
    Scan.Next(p.sc, p.d);
    SkipAnnots(p)
  end;
  assert((Kind(p) = Scan.Eof) or (Position(p) > oldPos), 60);
  assert(Valid(p), 100)
end Next;

(*@ purpose: Если текущая лексема вида kind, перейти дальше и вернуть true.
    pre 20: p # nil
    pre 21: (kind > Scan.Eof) & (kind <= Scan.MaxKind)
    old oldKind: Kind(p)
    post 60: result = (oldKind = kind)
    modifies: p^
    example: для текста "a;": Accept(p, Scan.Ident) = true, затем Accept(p, Scan.Ident) = false
*)
procedure Accept*(p: Parser; kind: integer): boolean;
  var result: boolean; oldKind: integer;
begin
  assert(p # nil, 20);
  assert((kind > Scan.Eof) & (kind <= Scan.MaxKind), 21);
  oldKind := Kind(p);
  result := oldKind = kind;
  if result then Next(p) end;
  assert(result = (oldKind = kind), 60);
  assert(Valid(p), 100);
  return result
end Accept;

(*@ purpose: Принять лексему вида kind; иначе остановить разбор с сообщением msg.
    pre 20: p # nil
    pre 21: (kind > Scan.Eof) & (kind <= Scan.MaxKind)
    old oldKind: Kind(p)
    post 60: Failed(p) or (oldKind = kind)
    modifies: p^
    example: для текста ";": Expect(p, Scan.Comma, "comma expected"): Failed(p) = true
*)
procedure Expect*(p: Parser; kind: integer; msg: array of char);
  var oldKind: integer;
begin
  assert(p # nil, 20);
  assert((kind > Scan.Eof) & (kind <= Scan.MaxKind), 21);
  oldKind := Kind(p);
  if oldKind = kind then Next(p) else Fail(p, msg) end;
  assert(Failed(p) or (oldKind = kind), 60);
  assert(Valid(p), 100)
end Expect;

(*@ purpose: Добавить в пул строк текст текущей лексемы Ident, Real или String и вернуть
      его номер; если не удалось, остановить разбор и вернуть Ast.NoStr.
    pre 20: p # nil
    pre 21: Failed(p) or (Kind(p) = Scan.Ident) or (Kind(p) = Scan.Real)
      or (Kind(p) = Scan.String)
    post 60: (result = Ast.NoStr) = Failed(p)
    post 61: Failed(p) or (result >= 0) & (result < Ast.StringCount(Tree(p)))
    modifies: p^
    example: для текста " foo": пул строк получает "foo", результат -- его номер
*)
procedure LexemeStr*(p: Parser): integer;
  var result: integer;
begin
  assert(p # nil, 20);
  assert(Failed(p) or (Kind(p) = Scan.Ident) or (Kind(p) = Scan.Real)
    or (Kind(p) = Scan.String), 21);
  result := Ast.NoStr;
  if ~p.failed then
    Scan.GetLexeme(p.sc, p.lex);
    if Ast.CanAddString(p.t, p.lex) then
      result := Ast.AddString(p.t, p.lex)
    else
      Fail(p, "too many strings")
    end
  end;
  assert((result = Ast.NoStr) = Failed(p), 60);
  assert(Failed(p) or (result >= 0) & (result < Ast.StringCount(Tree(p))), 61);
  assert(Valid(p), 100);
  return result
end LexemeStr;

(*@ purpose: Создать узел вида kind в позиции (line, col); NoNode, если разбор остановлен
      или пул узлов заполнен (в этом случае разбор останавливается).
    pre 20: p # nil
    pre 21: (kind >= 1) & (kind <= Ast.MaxKind)
    pre 22: (line >= 1) & (col >= 1)
    post 60: (result = Ast.NoNode) = Failed(p)
    post 61: (result = Ast.NoNode) or (Ast.Kind(Tree(p), result) = kind)
    modifies: p^, Tree(p)^
    example: Mk(p, Ast.NNil, 1, 1) = 1 в новом дереве
*)
procedure Mk*(p: Parser; kind, line, col: integer): integer;
  var result: integer;
begin
  assert(p # nil, 20);
  assert((kind >= 1) & (kind <= Ast.MaxKind), 21);
  assert((line >= 1) & (col >= 1), 22);
  result := Ast.NoNode;
  if ~p.failed then
    if Ast.Full(p.t) then Fail(p, "too many nodes")
    else result := Ast.Add(p.t, kind, line, col)
    end
  end;
  assert((result = Ast.NoNode) = Failed(p), 60);
  assert((result = Ast.NoNode) or (Ast.Kind(Tree(p), result) = kind), 61);
  assert(Valid(p), 100);
  return result
end Mk;

(*@ purpose: Присоединить узел n в конец списка (first, last); n = NoNode не меняет ничего.
    pre 20: p # nil
    pre 21: (first = Ast.NoNode) = (last = Ast.NoNode)
    pre 22: (last = Ast.NoNode) or Ast.IsNode(Tree(p), last)
    pre 23: (n = Ast.NoNode) or Ast.IsNode(Tree(p), n) & (n > last)
    post 60: (n = Ast.NoNode) or (last = n) & (first # Ast.NoNode)
    post 61: (n = Ast.NoNode) or (Ast.Next(Tree(p), n) = Ast.NoNode)
    modifies: first, last, Tree(p)^
    example: Link(p, f, l, a); Link(p, f, l, b): f = a, Next(a) = b, l = b
*)
procedure Link*(p: Parser; var first, last: integer; n: integer);
begin
  assert(p # nil, 20);
  assert((first = Ast.NoNode) = (last = Ast.NoNode), 21);
  assert((last = Ast.NoNode) or Ast.IsNode(Tree(p), last), 22);
  assert((n = Ast.NoNode) or Ast.IsNode(Tree(p), n) & (n > last), 23);
  if n # Ast.NoNode then
    if first = Ast.NoNode then first := n else Ast.SetNext(p.t, last, n) end;
    last := n
  end;
  assert((n = Ast.NoNode) or (last = n) & (first # Ast.NoNode), 60);
  assert((n = Ast.NoNode) or (Ast.Next(Tree(p), n) = Ast.NoNode), 61)
end Link;

(*@ purpose: Создать узлы NAnnot для отложенных аннотаций, связать их в список
      (first, last) и очистить очередь.
    pre 20: p # nil
    old oldPending: PendingCount(p)
    post 60: (first = Ast.NoNode) = (last = Ast.NoNode)
    post 61: PendingCount(p) = 0
    post 62: Failed(p) or ((first = Ast.NoNode) = (oldPending = 0))
    post -: узлы идут в порядке текста; у каждого str -- текст аннотации, позиция -- лексемы
    modifies: p^, first, last, Tree(p)^
    example: для текста из одной аннотации и слова x: TakeAnnots даёт список из одного узла NAnnot
*)
procedure TakeAnnots*(p: Parser; var first, last: integer);
  var oldPending, i, n: integer;
begin
  assert(p # nil, 20);
  oldPending := PendingCount(p);
  first := Ast.NoNode; last := Ast.NoNode;
  i := 0;
  (*@ invariant -: узлы для pend[0..i) созданы и связаны в (first, last)
      variant: p.np - i
  *)
  while i < p.np do
    n := Mk(p, Ast.NAnnot, p.pend[i].line, p.pend[i].col);
    if n # Ast.NoNode then Ast.SetStr(p.t, n, p.pend[i].str) end;
    Link(p, first, last, n);
    inc(i)
  end;
  p.np := 0;
  assert((first = Ast.NoNode) = (last = Ast.NoNode), 60);
  assert(PendingCount(p) = 0, 61);
  assert(Failed(p) or ((first = Ast.NoNode) = (oldPending = 0)), 62);
  assert(Valid(p), 100)
end TakeAnnots;

(*@ purpose: Создать разбор текста src: прочитать первую лексему.
    pre 20: t # nil
    pre 21: d # nil
    pre 22: Strings.Length(src) < len(src)
    pre 23: Strings.Length(src) < Limit
    pre 24: Diag.Total(d) < Limit
    post 60: result # nil
    post 61: Tree(result) = t
    post -: текущая лексема -- первая не аннотация; аннотации перед ней отложены
    modifies: d^
    example: New(" x", t, d): Kind = Scan.Ident, Failed = false
    example: New("$", t, d): Failed = true, Diag.Errors(d) = 1
*)
procedure New*(src: array of char; t: Ast.Tree; d: Diag.List): Parser;
  var result: Parser;
begin
  assert(t # nil, 20);
  assert(d # nil, 21);
  assert(Strings.Length(src) < len(src), 22);
  assert(Strings.Length(src) < Limit, 23);
  assert(Diag.Total(d) < Limit, 24);
  new(result);
  result.t := t; result.d := d; result.failed := false; result.np := 0;
  result.sc := Scan.New(src, d);
  SkipAnnots(result);
  assert(result # nil, 60);
  assert(Tree(result) = t, 61);
  assert(Valid(result), 100);
  return result
end New;

end PState.
