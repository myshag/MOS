(*@ module: ParseStmt
    kind: lib
    purpose: Разбор операторов и последовательностей операторов Оберона-К в узлы дерева.
    note: Разбор останавливается на первой ошибке (PState.Failed). Аннотации, встретившиеся
      в тексте, становятся узлами NAnnot в списке операторов в том месте, где их забирает
      Seq: перед оператором и в конце последовательности. Пустой оператор узла не создаёт.
      LOOP, EXIT и WITH не входят в подмножество и отвергаются. Ветвь ELSIF -- вложенный
      NIf в ветви else. CASE требует ветви ELSE (она может быть пустой). Процедуры цикла
      рекурсии Seq, Stmt, IfStmt, CaseStmt, Arm, WhileStmt, RepeatStmt и ForStmt объединены
      вариантом PState.Remaining(p): перед каждым повторным входом в одну и ту же процедуру
      потребляется хотя бы одна лексема.
*)
MODULE ParseStmt;

IMPORT Ast, ParseExpr, PState, Scan;

(*@ purpose: Дописать в конец списка (first, last) узлы NAnnot для отложенных аннотаций.
    pre 20: p # NIL
    pre 21: (first = Ast.NoNode) = (last = Ast.NoNode)
    pre 22: (last = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), last)
    post 60: (first = Ast.NoNode) = (last = Ast.NoNode)
    post 61: PState.PendingCount(p) = 0
    modifies: p^, first, last, PState.Tree(p)^
    example: для текста "(*@ a: b *) x": к списку добавляется один NAnnot
*)
PROCEDURE AppendAnnots*(p: PState.Parser; VAR first, last: INTEGER);
  VAR af, al: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT((first = Ast.NoNode) = (last = Ast.NoNode), 21);
  ASSERT((last = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), last), 22);
  PState.TakeAnnots(p, af, al);
  IF af # Ast.NoNode THEN
    IF first = Ast.NoNode THEN first := af ELSE Ast.SetNext(PState.Tree(p), last, af) END;
    last := al
  END;
  ASSERT((first = Ast.NoNode) = (last = Ast.NoNode), 60);
  ASSERT(PState.PendingCount(p) = 0, 61)
END AppendAnnots;

(*@ purpose: Разобрать метку варианта CASE: значение или диапазон lo..hi; результат -- NRange.
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NRange)
    modifies: p^, PState.Tree(p)^
    example: для текста "2..5": NRange с границами 2 и 5
*)
PROCEDURE Label(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, lo, hi: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  lo := ParseExpr.Expr(p);
  hi := Ast.NoNode;
  IF PState.Accept(p, Scan.Upto) THEN hi := ParseExpr.Expr(p) END;
  result := PState.Mk(p, Ast.NRange, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetChild(PState.Tree(p), result, 0, lo);
    Ast.SetChild(PState.Tree(p), result, 1, hi)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NRange), 61);
  RETURN result
END Label;

(*@ purpose: Разобрать оператор, начинающийся с обозначения: присваивание или вызов процедуры.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.Ident)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NAssign)
      OR (Ast.Kind(PState.Tree(p), result) = Ast.NCallStmt)
    modifies: p^, PState.Tree(p)^
    example: для текста "x := 1": NAssign
*)
PROCEDURE Simple(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, d, rhs, args, parens: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.Ident), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  d := ParseExpr.Designator(p);
  args := Ast.NoNode; parens := 0;
  IF PState.Kind(p) = Scan.Becomes THEN
    line := PState.Line(p); col := PState.Col(p);
    PState.Next(p);
    rhs := ParseExpr.Expr(p);
    result := PState.Mk(p, Ast.NAssign, line, col);
    IF result # Ast.NoNode THEN
      Ast.SetChild(PState.Tree(p), result, 0, d);
      Ast.SetChild(PState.Tree(p), result, 1, rhs)
    END
  ELSE
    IF PState.Accept(p, Scan.LParen) THEN
      parens := 1;
      IF PState.Kind(p) # Scan.RParen THEN args := ParseExpr.ExprList(p) END;
      PState.Expect(p, Scan.RParen, "right parenthesis expected")
    END;
    result := PState.Mk(p, Ast.NCallStmt, line, col);
    IF result # Ast.NoNode THEN
      Ast.SetVal(PState.Tree(p), result, parens);
      Ast.SetChild(PState.Tree(p), result, 0, d);
      Ast.SetChild(PState.Tree(p), result, 1, args)
    END
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NAssign)
      OR (Ast.Kind(PState.Tree(p), result) = Ast.NCallStmt), 61);
  RETURN result
END Simple;

(*@ purpose: Разобрать последовательность операторов через точку с запятой; результат --
      первый узел списка или NoNode, если операторов и аннотаций нет.
    pre 20: p # NIL
    post 60: PState.Failed(p) OR (result = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "x := 1; y := 2": два узла NAssign, связанные через next
*)
PROCEDURE ^ Seq*(p: PState.Parser): INTEGER;

(*@ purpose: Разобрать вариант CASE: метки через запятую, двоеточие и операторы; результат -- NArm.
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NArm)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "1, 3..5: x := 1": NArm с двумя метками
*)
PROCEDURE Arm(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, labels, last, body: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  labels := Ast.NoNode; last := Ast.NoNode;
  (*@ invariant -: labels и last -- начало и конец списка уже разобранных меток
      variant: PState.Remaining(p)
  *)
  REPEAT
    PState.Link(p, labels, last, Label(p))
  UNTIL ~PState.Accept(p, Scan.Comma);
  PState.Expect(p, Scan.Colon, "colon expected");
  body := Seq(p);
  result := PState.Mk(p, Ast.NArm, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetChild(PState.Tree(p), result, 0, labels);
    Ast.SetChild(PState.Tree(p), result, 1, body)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NArm), 61);
  RETURN result
END Arm;

(*@ purpose: Разобрать условный оператор или ветвь ELSIF как вложенный; END принимает
      самый внутренний.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR ((PState.Kind(p) = Scan.KwIf) OR (PState.Kind(p) = Scan.KwElsif))
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NIf)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "IF a THEN x := 1 END": NIf без ветви else
*)
PROCEDURE IfStmt(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, cond, thenPart, elsePart: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR ((PState.Kind(p) = Scan.KwIf) OR (PState.Kind(p) = Scan.KwElsif)), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  cond := ParseExpr.Expr(p);
  PState.Expect(p, Scan.KwThen, "THEN expected");
  thenPart := Seq(p);
  elsePart := Ast.NoNode;
  IF PState.Kind(p) = Scan.KwElsif THEN
    elsePart := IfStmt(p)
  ELSE
    IF PState.Accept(p, Scan.KwElse) THEN elsePart := Seq(p) END;
    PState.Expect(p, Scan.KwEnd, "END expected")
  END;
  result := PState.Mk(p, Ast.NIf, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetChild(PState.Tree(p), result, 0, cond);
    Ast.SetChild(PState.Tree(p), result, 1, thenPart);
    Ast.SetChild(PState.Tree(p), result, 2, elsePart)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NIf), 61);
  RETURN result
END IfStmt;

(*@ purpose: Разобрать оператор CASE с обязательной ветвью ELSE.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.KwCase)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NCase)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "CASE x OF 1: a := 1 ELSE END": NCase с одним вариантом
*)
PROCEDURE CaseStmt(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, e, arms, last, k, elsePart: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.KwCase), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  e := ParseExpr.Expr(p);
  PState.Expect(p, Scan.KwOf, "OF expected");
  arms := Ast.NoNode; last := Ast.NoNode;
  (*@ invariant -: arms и last -- начало и конец списка уже разобранных вариантов
      variant: PState.Remaining(p)
  *)
  REPEAT
    k := PState.Kind(p);
    IF (k # Scan.Bar) & (k # Scan.KwElse) & (k # Scan.KwEnd) THEN
      PState.Link(p, arms, last, Arm(p))
    END
  UNTIL ~PState.Accept(p, Scan.Bar);
  PState.Expect(p, Scan.KwElse, "ELSE expected");
  elsePart := Seq(p);
  PState.Expect(p, Scan.KwEnd, "END expected");
  result := PState.Mk(p, Ast.NCase, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetChild(PState.Tree(p), result, 0, e);
    Ast.SetChild(PState.Tree(p), result, 1, arms);
    Ast.SetChild(PState.Tree(p), result, 2, elsePart)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NCase), 61);
  RETURN result
END CaseStmt;

(*@ purpose: Разобрать оператор WHILE.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.KwWhile)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NWhile)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "WHILE a DO x := 1 END": NWhile
*)
PROCEDURE WhileStmt(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, cond, body: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.KwWhile), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  cond := ParseExpr.Expr(p);
  PState.Expect(p, Scan.KwDo, "DO expected");
  body := Seq(p);
  PState.Expect(p, Scan.KwEnd, "END expected");
  result := PState.Mk(p, Ast.NWhile, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetChild(PState.Tree(p), result, 0, cond);
    Ast.SetChild(PState.Tree(p), result, 1, body)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NWhile), 61);
  RETURN result
END WhileStmt;

(*@ purpose: Разобрать оператор REPEAT.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.KwRepeat)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NRepeat)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "REPEAT x := 1 UNTIL a": NRepeat
*)
PROCEDURE RepeatStmt(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, cond, body: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.KwRepeat), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  body := Seq(p);
  PState.Expect(p, Scan.KwUntil, "UNTIL expected");
  cond := ParseExpr.Expr(p);
  result := PState.Mk(p, Ast.NRepeat, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetChild(PState.Tree(p), result, 0, body);
    Ast.SetChild(PState.Tree(p), result, 1, cond)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NRepeat), 61);
  RETURN result
END RepeatStmt;

(*@ purpose: Разобрать оператор FOR с необязательным шагом BY.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.KwFor)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NFor)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "FOR i := 0 TO 9 DO END": NFor с переменной i
*)
PROCEDURE ForStmt(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, str, start, stop, step, body: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.KwFor), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  str := Ast.NoStr;
  IF PState.Kind(p) # Scan.Ident THEN PState.Fail(p, "identifier expected")
  ELSE
    str := PState.LexemeStr(p);
    PState.Next(p)
  END;
  PState.Expect(p, Scan.Becomes, "assignment expected");
  start := ParseExpr.Expr(p);
  PState.Expect(p, Scan.KwTo, "TO expected");
  stop := ParseExpr.Expr(p);
  step := Ast.NoNode;
  IF PState.Accept(p, Scan.KwBy) THEN step := ParseExpr.Expr(p) END;
  PState.Expect(p, Scan.KwDo, "DO expected");
  body := Seq(p);
  PState.Expect(p, Scan.KwEnd, "END expected");
  result := PState.Mk(p, Ast.NFor, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetStr(PState.Tree(p), result, str);
    Ast.SetChild(PState.Tree(p), result, 0, start);
    Ast.SetChild(PState.Tree(p), result, 1, stop);
    Ast.SetChild(PState.Tree(p), result, 2, step);
    Ast.SetChild(PState.Tree(p), result, 3, body)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NFor), 61);
  RETURN result
END ForStmt;

(*@ purpose: Разобрать оператор RETURN с необязательным выражением.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.KwReturn)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NReturn)
    modifies: p^, PState.Tree(p)^
    example: для текста "RETURN x": NReturn с выражением x
*)
PROCEDURE ReturnStmt(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, k, e: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.KwReturn), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  e := Ast.NoNode;
  k := PState.Kind(p);
  IF (k # Scan.Semicolon) & (k # Scan.KwEnd) & (k # Scan.KwElse) & (k # Scan.KwElsif)
      & (k # Scan.KwUntil) & (k # Scan.Bar) & (k # Scan.Eof) THEN
    e := ParseExpr.Expr(p)
  END;
  result := PState.Mk(p, Ast.NReturn, line, col);
  IF result # Ast.NoNode THEN Ast.SetChild(PState.Tree(p), result, 0, e) END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NReturn), 61);
  RETURN result
END ReturnStmt;

(*@ purpose: Разобрать один оператор; пустой оператор даёт NoNode без потребления лексем.
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (result = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), result)
    post 61: PState.Failed(p) OR (result # Ast.NoNode) OR (PState.Position(p) = oldPos)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "; x": результат NoNode
*)
PROCEDURE Stmt(p: PState.Parser): INTEGER;
  VAR result, oldPos, k: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  k := PState.Kind(p); result := Ast.NoNode;
  IF k = Scan.Ident THEN result := Simple(p)
  ELSIF k = Scan.KwIf THEN result := IfStmt(p)
  ELSIF k = Scan.KwCase THEN result := CaseStmt(p)
  ELSIF k = Scan.KwWhile THEN result := WhileStmt(p)
  ELSIF k = Scan.KwRepeat THEN result := RepeatStmt(p)
  ELSIF k = Scan.KwFor THEN result := ForStmt(p)
  ELSIF k = Scan.KwReturn THEN result := ReturnStmt(p)
  ELSIF (k = Scan.KwLoop) OR (k = Scan.KwExit) OR (k = Scan.KwWith) THEN
    PState.Fail(p, "LOOP, EXIT and WITH are not supported")
  ELSIF (k # Scan.Semicolon) & (k # Scan.KwEnd) & (k # Scan.KwElse) & (k # Scan.KwElsif)
      & (k # Scan.KwUntil) & (k # Scan.Bar) & (k # Scan.Eof) THEN
    PState.Fail(p, "statement expected")
  END;
  ASSERT(PState.Failed(p) OR (result = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), result), 60);
  ASSERT(PState.Failed(p) OR (result # Ast.NoNode) OR (PState.Position(p) = oldPos), 61);
  RETURN result
END Stmt;

PROCEDURE Seq*(p: PState.Parser): INTEGER;
  VAR result, first, last: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  first := Ast.NoNode; last := Ast.NoNode;
  (*@ invariant -: first и last -- начало и конец списка уже разобранных операторов
      variant: PState.Remaining(p)
  *)
  REPEAT
    AppendAnnots(p, first, last);
    PState.Link(p, first, last, Stmt(p))
  UNTIL ~PState.Accept(p, Scan.Semicolon);
  AppendAnnots(p, first, last);
  result := first;
  ASSERT(PState.Failed(p) OR (result = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), result), 60);
  RETURN result
END Seq;

END ParseStmt.
