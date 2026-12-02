(*@ module: ParseExpr
    kind: lib
    purpose: Разбор выражений и обозначений Оберона-К в узлы дерева.
    note: Разбор останавливается на первой ошибке (PState.Failed). Скобки вокруг выражения
      узла не создают. Обозначение M.x всегда разбирается как выбор поля NSelect над NIdent;
      квалификатор модуля в NIdent бывает только у Qualident. Вызов -- NCall; приведение
      типа и охрана типа не входят в подмножество, скобка после обозначения -- всегда вызов.
      Приоритеты: отношения ниже сложения, сложение ниже умножения, знак числа относится к
      первому слагаемому. Процедуры цикла рекурсии объединены вариантом
      PState.Remaining(p): перед каждым повторным входом в одну и ту же процедуру
      потребляется хотя бы одна лексема.
*)
MODULE ParseExpr;

IMPORT Ast, PState, Scan;

(*@ purpose: Создать узел NIdent из текущей лексемы-идентификатора и принять её.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.Ident)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста " x": результат -- NIdent со строкой x
*)
PROCEDURE Ident1(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, str: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.Ident), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  str := PState.LexemeStr(p);
  result := PState.Mk(p, Ast.NIdent, line, col);
  IF result # Ast.NoNode THEN Ast.SetStr(PState.Tree(p), result, str) END;
  PState.Next(p);
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END Ident1;

(*@ purpose: Разобрать имя, возможно с квалификатором M.name; результат -- NIdent (у
      квалифицированного c0 -- NIdent модуля).
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста "M.T": результат -- NIdent T с c0 = NIdent M
*)
PROCEDURE Qualident*(p: PState.Parser): INTEGER;
  VAR result, oldPos, second: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  result := Ast.NoNode;
  IF PState.Kind(p) # Scan.Ident THEN PState.Fail(p, "identifier expected")
  ELSE
    result := Ident1(p);
    IF ~PState.Failed(p) & (PState.Kind(p) = Scan.Dot) THEN
      PState.Next(p);
      IF PState.Kind(p) # Scan.Ident THEN PState.Fail(p, "identifier expected")
      ELSE
        second := Ident1(p);
        IF second # Ast.NoNode THEN
          Ast.SetChild(PState.Tree(p), second, 0, result);
          result := second
        END
      END
    END
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END Qualident;

(*@ purpose: Создать узел NBinary с операцией op и операндами left и right.
    pre 20: p # NIL
    pre 21: (line >= 1) & (col >= 1)
    pre 22: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), left)
      & Ast.IsNode(PState.Tree(p), right)
    post 60: (result = Ast.NoNode) = PState.Failed(p)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NBinary)
      & (Ast.Val(PState.Tree(p), result) = op)
      & (Ast.Child(PState.Tree(p), result, 0) = left)
      & (Ast.Child(PState.Tree(p), result, 1) = right)
    modifies: p^, PState.Tree(p)^
*)
PROCEDURE Bin(p: PState.Parser; op, line, col, left, right: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT((line >= 1) & (col >= 1), 21);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), left)
    & Ast.IsNode(PState.Tree(p), right), 22);
  result := PState.Mk(p, Ast.NBinary, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetVal(PState.Tree(p), result, op);
    Ast.SetChild(PState.Tree(p), result, 0, left);
    Ast.SetChild(PState.Tree(p), result, 1, right)
  END;
  ASSERT((result = Ast.NoNode) = PState.Failed(p), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NBinary)
    & (Ast.Val(PState.Tree(p), result) = op)
    & (Ast.Child(PState.Tree(p), result, 0) = left)
    & (Ast.Child(PState.Tree(p), result, 1) = right), 61);
  RETURN result
END Bin;

(*@ purpose: Создать узел NUnary с операцией op и операндом operand.
    pre 20: p # NIL
    pre 21: (line >= 1) & (col >= 1)
    pre 22: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), operand)
    post 60: (result = Ast.NoNode) = PState.Failed(p)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NUnary)
      & (Ast.Val(PState.Tree(p), result) = op)
      & (Ast.Child(PState.Tree(p), result, 0) = operand)
    modifies: p^, PState.Tree(p)^
*)
PROCEDURE Un(p: PState.Parser; op, line, col, operand: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT((line >= 1) & (col >= 1), 21);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), operand), 22);
  result := PState.Mk(p, Ast.NUnary, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetVal(PState.Tree(p), result, op);
    Ast.SetChild(PState.Tree(p), result, 0, operand)
  END;
  ASSERT((result = Ast.NoNode) = PState.Failed(p), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NUnary)
    & (Ast.Val(PState.Tree(p), result) = op)
    & (Ast.Child(PState.Tree(p), result, 0) = operand), 61);
  RETURN result
END Un;

(*@ purpose: Разобрать литерал: число, знак, строку или NIL.
    pre 20: p # NIL
    pre 21: (PState.Kind(p) = Scan.Int) OR (PState.Kind(p) = Scan.Char) OR (PState.Kind(p) =
      Scan.Real)
    OR (PState.Kind(p) = Scan.String) OR (PState.Kind(p) = Scan.KwNil)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста " 42": результат -- NIntLit со значением 42
*)
PROCEDURE Literal(p: PState.Parser): INTEGER;
  VAR result, oldPos, k, nk, line, col, str: INTEGER; val: LONGINT;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT((PState.Kind(p) = Scan.Int) OR (PState.Kind(p) = Scan.Char) OR (PState.Kind(p) = Scan.Real)
    OR (PState.Kind(p) = Scan.String) OR (PState.Kind(p) = Scan.KwNil), 21);
  oldPos := PState.Position(p);
  k := PState.Kind(p); line := PState.Line(p); col := PState.Col(p);
  val := 0; str := Ast.NoStr; nk := Ast.NNil;
  IF k = Scan.Int THEN nk := Ast.NIntLit; val := PState.IntValue(p)
  ELSIF k = Scan.Char THEN nk := Ast.NCharLit; val := PState.IntValue(p)
  ELSIF k = Scan.Real THEN nk := Ast.NRealLit; str := PState.LexemeStr(p)
  ELSIF k = Scan.String THEN nk := Ast.NStringLit; str := PState.LexemeStr(p)
  END;
  result := PState.Mk(p, nk, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetVal(PState.Tree(p), result, val);
    Ast.SetStr(PState.Tree(p), result, str)
  END;
  PState.Next(p);
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END Literal;

(*@ purpose: Разобрать выражение: простое выражение с необязательным отношением.
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "a + b * c" умножение вложено в сложение
*)
PROCEDURE ^ Expr*(p: PState.Parser): INTEGER;

(*@ purpose: Разобрать список выражений через запятую; результат -- первый узел списка (связаны
      через next).
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "a, b": два узла, связанные через next
*)
PROCEDURE ExprList*(p: PState.Parser): INTEGER;
  VAR result, oldPos, first, last: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  first := Ast.NoNode; last := Ast.NoNode;
  (*@ invariant -: first и last -- начало и конец списка уже разобранных выражений
      variant: PState.Remaining(p)
  *)
  REPEAT
    PState.Link(p, first, last, Expr(p))
  UNTIL ~PState.Accept(p, Scan.Comma);
  result := first;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END ExprList;

(*@ purpose: Разобрать обозначение: имя с выбором поля, индексами и разыменованием; скобка вызова не
      принимается.
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "a.b[i]^": результат -- разыменование индекса выбора
*)
PROCEDURE Designator*(p: PState.Parser): INTEGER;
  VAR result, oldPos, k, line, col, n, list, str: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  result := Ast.NoNode;
  IF PState.Kind(p) # Scan.Ident THEN PState.Fail(p, "identifier expected")
  ELSE result := Ident1(p)
  END;
  k := PState.Kind(p);
  (*@ invariant -: result -- обозначение, разобранное к этому моменту
      variant: PState.Remaining(p)
  *)
  WHILE (k = Scan.Dot) OR (k = Scan.LBrack) OR (k = Scan.Caret) DO
    line := PState.Line(p); col := PState.Col(p);
    PState.Next(p);
    n := Ast.NoNode;
    IF k = Scan.Dot THEN
      IF PState.Kind(p) # Scan.Ident THEN PState.Fail(p, "field name expected")
      ELSE
        str := PState.LexemeStr(p);
        n := PState.Mk(p, Ast.NSelect, line, col);
        IF n # Ast.NoNode THEN Ast.SetStr(PState.Tree(p), n, str) END;
        PState.Next(p)
      END
    ELSIF k = Scan.LBrack THEN
      list := ExprList(p);
      PState.Expect(p, Scan.RBrack, "] expected");
      n := PState.Mk(p, Ast.NIndex, line, col);
      IF n # Ast.NoNode THEN Ast.SetChild(PState.Tree(p), n, 1, list) END
    ELSE
      n := PState.Mk(p, Ast.NDeref, line, col)
    END;
    IF n # Ast.NoNode THEN Ast.SetChild(PState.Tree(p), n, 0, result) END;
    result := n;
    k := PState.Kind(p)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END Designator;

(*@ purpose: Разобрать множество в фигурных скобках с элементами и диапазонами.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.LBrace)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "{1, 3..5}": NSet из двух NElement
*)
PROCEDURE SetExpr(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, eline, ecol, lo, hi, el, first, last: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.LBrace), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  first := Ast.NoNode; last := Ast.NoNode;
  IF PState.Kind(p) # Scan.RBrace THEN
    (*@ invariant -: first и last -- начало и конец списка разобранных элементов
        variant: PState.Remaining(p)
    *)
    REPEAT
      eline := PState.Line(p); ecol := PState.Col(p);
      lo := Expr(p);
      hi := Ast.NoNode;
      IF PState.Accept(p, Scan.Upto) THEN hi := Expr(p) END;
      el := PState.Mk(p, Ast.NElement, eline, ecol);
      IF el # Ast.NoNode THEN
        Ast.SetChild(PState.Tree(p), el, 0, lo);
        Ast.SetChild(PState.Tree(p), el, 1, hi)
      END;
      PState.Link(p, first, last, el)
    UNTIL ~PState.Accept(p, Scan.Comma)
  END;
  PState.Expect(p, Scan.RBrace, "} expected");
  result := PState.Mk(p, Ast.NSet, line, col);
  IF result # Ast.NoNode THEN Ast.SetChild(PState.Tree(p), result, 0, first) END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END SetExpr;

(*@ purpose: Разобрать множитель: литерал, множество, выражение в скобках, отрицание или обозначение
      с вызовом.
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "f(x)": результат -- NCall
*)
PROCEDURE Factor(p: PState.Parser): INTEGER;
  VAR result, oldPos, k, line, col, n, args: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  k := PState.Kind(p); line := PState.Line(p); col := PState.Col(p);
  result := Ast.NoNode;
  IF (k = Scan.Int) OR (k = Scan.Char) OR (k = Scan.Real) OR (k = Scan.String)
      OR (k = Scan.KwNil) THEN
    result := Literal(p)
  ELSIF k = Scan.LBrace THEN result := SetExpr(p)
  ELSIF k = Scan.LParen THEN
    PState.Next(p);
    result := Expr(p);
    PState.Expect(p, Scan.RParen, ") expected")
  ELSIF k = Scan.Tilde THEN
    PState.Next(p);
    n := Factor(p);
    result := Un(p, Scan.Tilde, line, col, n)
  ELSIF k = Scan.Ident THEN
    result := Designator(p);
    (*@ invariant -: result -- выражение, разобранное к этому моменту
        variant: PState.Remaining(p)
    *)
    WHILE ~PState.Failed(p) & (PState.Kind(p) = Scan.LParen) DO
      line := PState.Line(p); col := PState.Col(p);
      PState.Next(p);
      args := Ast.NoNode;
      IF PState.Kind(p) # Scan.RParen THEN args := ExprList(p) END;
      PState.Expect(p, Scan.RParen, ") expected");
      n := PState.Mk(p, Ast.NCall, line, col);
      IF n # Ast.NoNode THEN
        Ast.SetChild(PState.Tree(p), n, 0, result);
        Ast.SetChild(PState.Tree(p), n, 1, args);
        result := n
      END
    END
  ELSE PState.Fail(p, "expression expected")
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END Factor;

(*@ purpose: Разобрать слагаемое: множители с операциями умножения, деления, DIV, MOD и &,
      левоассоциативно.
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "a * b / c": деление над умножением, левоассоциативно
*)
PROCEDURE Term(p: PState.Parser): INTEGER;
  VAR result, oldPos, k, op, line, col, right: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  result := Factor(p);
  k := PState.Kind(p);
  (*@ invariant -: result -- разобранная часть слагаемого
      variant: PState.Remaining(p)
  *)
  WHILE (k = Scan.Times) OR (k = Scan.Slash) OR (k = Scan.KwDiv) OR (k = Scan.KwMod)
      OR (k = Scan.And) DO
    op := k; line := PState.Line(p); col := PState.Col(p);
    PState.Next(p);
    right := Factor(p);
    result := Bin(p, op, line, col, result, right);
    k := PState.Kind(p)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END Term;

(*@ purpose: Разобрать простое выражение: необязательный знак, слагаемые с операциями (+, -, OR),
      левоассоциативно.
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "-a + b": знак относится к a, затем сложение
*)
PROCEDURE SimpleExpr(p: PState.Parser): INTEGER;
  VAR result, oldPos, k, op, line, col, right: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  k := PState.Kind(p); line := PState.Line(p); col := PState.Col(p);
  IF (k = Scan.Plus) OR (k = Scan.Minus) THEN
    PState.Next(p);
    right := Term(p);
    result := Un(p, k, line, col, right)
  ELSE result := Term(p)
  END;
  k := PState.Kind(p);
  (*@ invariant -: result -- разобранная часть простого выражения
      variant: PState.Remaining(p)
  *)
  WHILE (k = Scan.Plus) OR (k = Scan.Minus) OR (k = Scan.KwOr) DO
    op := k; line := PState.Line(p); col := PState.Col(p);
    PState.Next(p);
    right := Term(p);
    result := Bin(p, op, line, col, result, right);
    k := PState.Kind(p)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END SimpleExpr;

PROCEDURE Expr*(p: PState.Parser): INTEGER;
  VAR result, oldPos, k, line, col, right: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  result := SimpleExpr(p);
  k := PState.Kind(p); line := PState.Line(p); col := PState.Col(p);
  IF (k = Scan.Eql) OR (k = Scan.Neq) OR (k = Scan.Lss) OR (k = Scan.Leq)
      OR (k = Scan.Gtr) OR (k = Scan.Geq) OR (k = Scan.KwIn) THEN
    PState.Next(p);
    right := SimpleExpr(p);
    result := Bin(p, k, line, col, result, right)
  ELSIF k = Scan.KwIs THEN PState.Fail(p, "IS is not supported")
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END Expr;

END ParseExpr.
