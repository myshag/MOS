(*@ module: ParseType
    kind: lib
    purpose: Разбор типов, групп имён с типом и формальных параметров Оберона-К в узлы дерева.
    note: Разбор останавливается на первой ошибке (PState.Failed). Группа имён с одним типом
      (a, b: T) даёт по узлу на имя; все они ссылаются на один и тот же узел типа, созданный
      раньше них. Расширение записи, метка экспорта минус и экспорт параметров не входят в
      подмножество и отвергаются. Процедуры цикла рекурсии Type, Group, FormalPars, ArrayType,
      RecordType, PointerType и ProcType объединены вариантом PState.Remaining(p): перед
      каждым повторным входом в одну и ту же процедуру потребляется хотя бы одна лексема.
*)
MODULE ParseType;

IMPORT Ast, ParseExpr, PState, Scan;

CONST
  MaxNames* = 32;   (* наибольшее число имён в одной группе *)

(*@ purpose: Разобрать тип: имя, массив, запись, указатель или процедурный тип.
    pre 20: p # NIL
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "ARRAY 10 OF INTEGER": NArrayType с длиной 10 и элементом INTEGER
*)
PROCEDURE ^ Type*(p: PState.Parser): INTEGER;

(*@ purpose: Разобрать группу "имя {, имя}: тип" и дописать по узлу вида kind на имя в конец
      списка (first, last); у NParam val = varFlag, у остальных val = 1 для имени со знаком *.
    pre 20: p # NIL
    pre 21: (kind = Ast.NField) OR (kind = Ast.NVarDecl) OR (kind = Ast.NParam)
    pre 22: (varFlag = 0) OR (varFlag = 1)
    pre 23: (first = Ast.NoNode) = (last = Ast.NoNode)
    pre 24: (last = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), last)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR Ast.IsNode(PState.Tree(p), last)
    post 62: (first = Ast.NoNode) = (last = Ast.NoNode)
    variant: PState.Remaining(p)
    modifies: p^, first, last, PState.Tree(p)^
    example: для текста "a*, b: T" и NVarDecl: узлы a (экспорт) и b с общим типом T
*)
PROCEDURE Group*(p: PState.Parser; kind, varFlag: INTEGER; VAR first, last: INTEGER);
  VAR oldPos, n, i, k, ty, node, val: INTEGER;
    strs, lines, cols, exps: ARRAY MaxNames OF INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT((kind = Ast.NField) OR (kind = Ast.NVarDecl) OR (kind = Ast.NParam), 21);
  ASSERT((varFlag = 0) OR (varFlag = 1), 22);
  ASSERT((first = Ast.NoNode) = (last = Ast.NoNode), 23);
  ASSERT((last = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), last), 24);
  oldPos := PState.Position(p);
  n := 0;
  (*@ invariant -: в массивах strs, lines, cols, exps разобраны n имён группы
      variant: PState.Remaining(p)
  *)
  REPEAT
    k := PState.Kind(p);
    IF k # Scan.Ident THEN PState.Fail(p, "identifier expected")
    ELSIF n = MaxNames THEN PState.Fail(p, "too many names in one declaration")
    ELSE
      strs[n] := PState.LexemeStr(p); lines[n] := PState.Line(p); cols[n] := PState.Col(p);
      exps[n] := 0;
      PState.Next(p);
      k := PState.Kind(p);
      IF (k = Scan.Times) & (kind = Ast.NParam) THEN
        PState.Fail(p, "parameters cannot be exported")
      ELSIF k = Scan.Times THEN exps[n] := 1; PState.Next(p)
      ELSIF k = Scan.Minus THEN PState.Fail(p, "read-only export mark is not supported")
      END;
      INC(n)
    END
  UNTIL ~PState.Accept(p, Scan.Comma);
  PState.Expect(p, Scan.Colon, "colon expected");
  ty := Type(p);
  i := 0;
  (*@ invariant -: узлы для имён 0..i-1 дописаны в список
      variant: n - i
  *)
  WHILE i < n DO
    node := PState.Mk(p, kind, lines[i], cols[i]);
    IF node # Ast.NoNode THEN
      IF kind = Ast.NParam THEN val := varFlag ELSE val := exps[i] END;
      Ast.SetStr(PState.Tree(p), node, strs[i]);
      Ast.SetVal(PState.Tree(p), node, val);
      Ast.SetChild(PState.Tree(p), node, 0, ty)
    END;
    PState.Link(p, first, last, node);
    INC(i)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), last), 61);
  ASSERT((first = Ast.NoNode) = (last = Ast.NoNode), 62)
END Group;

(*@ purpose: Разобрать необязательные формальные параметры со скобками и тип результата;
      params -- список NParam, result -- имя типа результата; без скобок оба пусты.
    pre 20: p # NIL
    post 60: (params = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), params)
    post 61: (result = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), result)
    post 62: (result = Ast.NoNode) OR (params # Ast.NoNode) OR PState.Failed(p)
      OR (Ast.Kind(PState.Tree(p), result) = Ast.NIdent)
    variant: PState.Remaining(p)
    modifies: p^, params, result, PState.Tree(p)^
    example: для текста "(x: T): R": один NParam и результат R
*)
PROCEDURE FormalPars*(p: PState.Parser; VAR params, result: INTEGER);
  VAR v: INTEGER; tail: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  params := Ast.NoNode; result := Ast.NoNode; tail := Ast.NoNode;
  IF PState.Accept(p, Scan.LParen) THEN
    IF PState.Kind(p) # Scan.RParen THEN
      (*@ invariant -: params -- список уже разобранных параметров, tail -- его конец
          variant: PState.Remaining(p)
      *)
      REPEAT
        v := 0;
        IF PState.Accept(p, Scan.KwVar) THEN v := 1 END;
        Group(p, Ast.NParam, v, params, tail)
      UNTIL ~PState.Accept(p, Scan.Semicolon)
    END;
    PState.Expect(p, Scan.RParen, "right parenthesis expected");
    IF PState.Accept(p, Scan.Colon) THEN result := ParseExpr.Qualident(p) END
  END;
  ASSERT((params = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), params), 60);
  ASSERT((result = Ast.NoNode) OR Ast.IsNode(PState.Tree(p), result), 61);
  ASSERT((result = Ast.NoNode) OR (params # Ast.NoNode) OR PState.Failed(p)
    OR (Ast.Kind(PState.Tree(p), result) = Ast.NIdent), 62)
END FormalPars;

(*@ purpose: Разобрать тип массива: ARRAY [длины] OF тип.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.KwArray)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NArrayType)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "ARRAY OF CHAR": открытый массив без длин
*)
PROCEDURE ArrayType(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, lens, elem: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.KwArray), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  lens := Ast.NoNode;
  IF PState.Kind(p) # Scan.KwOf THEN lens := ParseExpr.ExprList(p) END;
  PState.Expect(p, Scan.KwOf, "OF expected");
  elem := Type(p);
  result := PState.Mk(p, Ast.NArrayType, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetChild(PState.Tree(p), result, 0, lens);
    Ast.SetChild(PState.Tree(p), result, 1, elem)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NArrayType), 61);
  RETURN result
END ArrayType;

(*@ purpose: Разобрать тип записи: RECORD [поля] END; расширение записи отвергается.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.KwRecord)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NRecordType)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "RECORD x, y: INTEGER END": два NField с общим типом
*)
PROCEDURE RecordType(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, first, last: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.KwRecord), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  first := Ast.NoNode; last := Ast.NoNode;
  IF PState.Kind(p) = Scan.LParen THEN
    PState.Fail(p, "record extension is not supported")
  END;
  (*@ invariant -: first и last -- начало и конец списка уже разобранных полей
      variant: PState.Remaining(p)
  *)
  REPEAT
    IF PState.Kind(p) = Scan.Ident THEN Group(p, Ast.NField, 0, first, last) END
  UNTIL ~PState.Accept(p, Scan.Semicolon);
  PState.Expect(p, Scan.KwEnd, "END expected");
  result := PState.Mk(p, Ast.NRecordType, line, col);
  IF result # Ast.NoNode THEN Ast.SetChild(PState.Tree(p), result, 0, first) END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NRecordType), 61);
  RETURN result
END RecordType;

(*@ purpose: Разобрать тип указателя: POINTER TO тип.
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.KwPointer)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NPointerType)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "POINTER TO T": NPointerType с базой T
*)
PROCEDURE PointerType(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, base: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.KwPointer), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  PState.Expect(p, Scan.KwTo, "TO expected");
  base := Type(p);
  result := PState.Mk(p, Ast.NPointerType, line, col);
  IF result # Ast.NoNode THEN Ast.SetChild(PState.Tree(p), result, 0, base) END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NPointerType), 61);
  RETURN result
END PointerType;

(*@ purpose: Разобрать процедурный тип: PROCEDURE [формальные параметры].
    pre 20: p # NIL
    pre 21: PState.Failed(p) OR (PState.Kind(p) = Scan.KwProcedure)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) OR (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NProcType)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "PROCEDURE (x: T): R": NProcType с параметром и результатом
*)
PROCEDURE ProcType(p: PState.Parser): INTEGER;
  VAR result, oldPos, line, col, params, res: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  ASSERT(PState.Failed(p) OR (PState.Kind(p) = Scan.KwProcedure), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  FormalPars(p, params, res);
  result := PState.Mk(p, Ast.NProcType, line, col);
  IF result # Ast.NoNode THEN
    Ast.SetChild(PState.Tree(p), result, 0, params);
    Ast.SetChild(PState.Tree(p), result, 1, res)
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR (Ast.Kind(PState.Tree(p), result) = Ast.NProcType), 61);
  RETURN result
END ProcType;

PROCEDURE Type*(p: PState.Parser): INTEGER;
  VAR result, oldPos, k: INTEGER;
BEGIN
  ASSERT(p # NIL, 20);
  oldPos := PState.Position(p);
  k := PState.Kind(p); result := Ast.NoNode;
  IF k = Scan.Ident THEN result := ParseExpr.Qualident(p)
  ELSIF k = Scan.KwArray THEN result := ArrayType(p)
  ELSIF k = Scan.KwRecord THEN result := RecordType(p)
  ELSIF k = Scan.KwPointer THEN result := PointerType(p)
  ELSIF k = Scan.KwProcedure THEN result := ProcType(p)
  ELSE PState.Fail(p, "type expected")
  END;
  ASSERT(PState.Failed(p) OR (PState.Position(p) > oldPos), 60);
  ASSERT(PState.Failed(p) OR Ast.IsNode(PState.Tree(p), result), 61);
  RETURN result
END Type;

END ParseType.
