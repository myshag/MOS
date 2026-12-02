(*@ module: AstShow
    kind: lib
    purpose: Текстовое представление узла дерева в виде S-выражения для тестов и отладки.
    note: Формат: идентификатор -- имя (с квалификатором M.name); число -- цифры; знак -- #код;
      строка -- в двойных кавычках; составной узел -- (знак дети...); списки печатаются
      подряд. Отсутствующий дочерний узел не печатается; элемент списка с номером не меньше
      номера родителя печатается как ?. Узлы видов, не описанных здесь, печатаются как
      (kN дети...), где N -- вид. Типы: (array длины... элемент), (record поля...),
      (pointer база), (proc параметры... результат); поле -- (field имя типа) с * у
      экспортируемого; параметр -- (param имя тип) или (var имя тип).
*)
MODULE AstShow;

IMPORT Ast, Scan, Strings;

CONST
  NameBuf = 256;

(*@ purpose: Дописать x в конец s с усечением до размера s.
    pre 20: Strings.Length(s) < LEN(s)
    post 60: Strings.Length(s) < LEN(s)
    modifies: s
*)
PROCEDURE Put(VAR s: ARRAY OF CHAR; x: ARRAY OF CHAR);
  VAR len, i: INTEGER;
BEGIN
  ASSERT(Strings.Length(s) < LEN(s), 20);
  len := Strings.Length(s); i := 0;
  (*@ invariant -: s содержит прежнее содержимое и x[0..i), len + i < LEN(s)
      variant: LEN(s) - len - i
  *)
  WHILE (len + i < LEN(s) - 1) & (i < LEN(x)) & (x[i] # 0X) DO
    s[len + i] := x[i]; INC(i)
  END;
  s[len + i] := 0X;
  ASSERT(Strings.Length(s) < LEN(s), 60)
END Put;

(*@ purpose: Дописать десятичную запись v в конец s.
    pre 20: Strings.Length(s) < LEN(s)
    modifies: s
*)
PROCEDURE PutInt(VAR s: ARRAY OF CHAR; v: LONGINT);
  VAR digits: ARRAY 24 OF CHAR; i: INTEGER; one: ARRAY 2 OF CHAR;
BEGIN
  ASSERT(Strings.Length(s) < LEN(s), 20);
  IF v < 0 THEN
    Put(s, "-");
    IF v = MIN(LONGINT) THEN Put(s, "?"); v := 0 ELSE v := -v END
  END;
  i := 0;
  (*@ invariant -: digits[0..i) -- младшие цифры v, разделённого на 10 i раз
      variant: v
  *)
  REPEAT
    digits[i] := CHR(ORD("0") + SHORT(v MOD 10)); INC(i); v := v DIV 10
  UNTIL v = 0;
  one[1] := 0X;
  (*@ invariant -: напечатаны старшие цифры digits[i..]
      variant: i
  *)
  WHILE i > 0 DO DEC(i); one[0] := digits[i]; Put(s, one) END
END PutInt;

(*@ purpose: Дописать строку номер i пула дерева или ?, если её нет или она слишком длинная.
    pre 20: t # NIL
    pre 21: Strings.Length(s) < LEN(s)
    modifies: s
*)
PROCEDURE PutStr(t: Ast.Tree; i: INTEGER; VAR s: ARRAY OF CHAR);
  VAR buf: ARRAY NameBuf OF CHAR;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(Strings.Length(s) < LEN(s), 21);
  IF (i >= 0) & (i < Ast.StringCount(t)) & (Ast.StringLength(t, i) < NameBuf) THEN
    Ast.GetString(t, i, buf); Put(s, buf)
  ELSE
    Put(s, "?")
  END
END PutStr;

(*@ purpose: Дописать запись знака операции op (вид лексемы Scan).
    pre 20: Strings.Length(s) < LEN(s)
    modifies: s
*)
PROCEDURE PutOp(op: INTEGER; VAR s: ARRAY OF CHAR);
BEGIN
  ASSERT(Strings.Length(s) < LEN(s), 20);
  CASE op OF
    Scan.Plus: Put(s, "+")
  | Scan.Minus: Put(s, "-")
  | Scan.Times: Put(s, "*")
  | Scan.Slash: Put(s, "/")
  | Scan.Tilde: Put(s, "~")
  | Scan.And: Put(s, "&")
  | Scan.Eql: Put(s, "=")
  | Scan.Neq: Put(s, "#")
  | Scan.Lss: Put(s, "<")
  | Scan.Leq: Put(s, "<=")
  | Scan.Gtr: Put(s, ">")
  | Scan.Geq: Put(s, ">=")
  | Scan.KwDiv: Put(s, "div")
  | Scan.KwMod: Put(s, "mod")
  | Scan.KwOr: Put(s, "or")
  | Scan.KwIn: Put(s, "in")
  | Scan.KwIs: Put(s, "is")
  ELSE Put(s, "?op")
  END
END PutOp;

(*@ purpose: Открывающая часть составного узла: скобка и заголовок h.
    pre 20: Strings.Length(s) < LEN(s)
    modifies: s
*)
PROCEDURE Open(VAR s: ARRAY OF CHAR; h: ARRAY OF CHAR);
BEGIN
  ASSERT(Strings.Length(s) < LEN(s), 20);
  Put(s, "("); Put(s, h)
END Open;

(*@ purpose: Дописать пробел, имя узла n и знак * у экспортируемого поля.
    pre 20: t # NIL
    pre 21: Ast.IsNode(t, n)
    pre 22: Strings.Length(s) < LEN(s)
    modifies: s
*)
PROCEDURE PutName(t: Ast.Tree; n: INTEGER; VAR s: ARRAY OF CHAR);
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(Ast.IsNode(t, n), 21);
  ASSERT(Strings.Length(s) < LEN(s), 22);
  Put(s, " "); PutStr(t, Ast.Str(t, n), s);
  IF (Ast.Kind(t, n) = Ast.NField) & (Ast.Val(t, n) = 1) THEN Put(s, "*") END
END PutName;

(*@ purpose: Дописать открывающую скобку и заголовок составного узла n вида k.
    pre 20: t # NIL
    pre 21: Ast.IsNode(t, n)
    pre 22: Strings.Length(s) < LEN(s)
    modifies: s
*)
PROCEDURE Head(t: Ast.Tree; n, k: INTEGER; VAR s: ARRAY OF CHAR);
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(Ast.IsNode(t, n), 21);
  ASSERT(Strings.Length(s) < LEN(s), 22);
  IF (k = Ast.NUnary) OR (k = Ast.NBinary) THEN
    Open(s, ""); PutOp(SHORT(Ast.Val(t, n)), s)
  ELSIF k = Ast.NSet THEN Open(s, "set")
  ELSIF (k = Ast.NElement) OR (k = Ast.NRange) THEN Open(s, "..")
  ELSIF k = Ast.NSelect THEN Open(s, ".")
  ELSIF k = Ast.NIndex THEN Open(s, "[]")
  ELSIF k = Ast.NDeref THEN Open(s, "^")
  ELSIF k = Ast.NCall THEN Open(s, "call")
  ELSIF k = Ast.NArrayType THEN Open(s, "array")
  ELSIF k = Ast.NRecordType THEN Open(s, "record")
  ELSIF k = Ast.NPointerType THEN Open(s, "pointer")
  ELSIF k = Ast.NProcType THEN Open(s, "proc")
  ELSIF k = Ast.NField THEN Open(s, "field"); PutName(t, n, s)
  ELSIF (k = Ast.NParam) & (Ast.Val(t, n) = 1) THEN Open(s, "var"); PutName(t, n, s)
  ELSIF k = Ast.NParam THEN Open(s, "param"); PutName(t, n, s)
  ELSIF k = Ast.NAssign THEN Open(s, ":=")
  ELSIF (k = Ast.NCallStmt) & (Ast.Val(t, n) = 1) THEN Open(s, "do()")
  ELSIF k = Ast.NCallStmt THEN Open(s, "do")
  ELSIF k = Ast.NIf THEN Open(s, "if")
  ELSIF k = Ast.NCase THEN Open(s, "case")
  ELSIF k = Ast.NArm THEN Open(s, "arm")
  ELSIF k = Ast.NWhile THEN Open(s, "while")
  ELSIF k = Ast.NRepeat THEN Open(s, "repeat")
  ELSIF k = Ast.NFor THEN Open(s, "for"); PutName(t, n, s)
  ELSIF k = Ast.NReturn THEN Open(s, "return")
  ELSIF k = Ast.NAnnot THEN Open(s, "@"); Put(s, " "); Put(s, '"'); PutStr(t, Ast.Str(t, n), s); Put(s, '"')
  ELSE Open(s, "k"); PutInt(s, k)
  END
END Head;

PROCEDURE ^ Show(t: Ast.Tree; n: INTEGER; VAR s: ARRAY OF CHAR);

(*@ purpose: Дописать пробел и каждый элемент списка, начиная с first, как дочерний узел
      родителя parent; элемент с номером не меньше parent печатается как ?.
    pre 20: t # NIL
    pre 21: Strings.Length(s) < LEN(s)
    pre 22: (first = Ast.NoNode) OR Ast.IsNode(t, first)
    variant: parent
    modifies: s
*)
PROCEDURE List(t: Ast.Tree; parent, first: INTEGER; VAR s: ARRAY OF CHAR);
  VAR m: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(Strings.Length(s) < LEN(s), 21);
  ASSERT((first = Ast.NoNode) OR Ast.IsNode(t, first), 22);
  m := first;
  (*@ invariant -: напечатаны элементы списка до m
      variant: Ast.Count(t) - m
  *)
  WHILE m # Ast.NoNode DO
    Put(s, " ");
    IF m < parent THEN Show(t, m, s) ELSE Put(s, "?") END;
    m := Ast.Next(t, m)
  END
END List;

(*@ purpose: Вид обёртки списка в ячейке slot узла вида k: 0 -- нет, 1 -- (seq ...),
      2 -- (else ...) всегда, 3 -- (seq ...) только если список не пуст.
    post 60: (result >= 0) & (result <= 3)
    modifies: -
*)
PROCEDURE Wrap(k, slot: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  result := 0;
  IF ((k = Ast.NIf) & (slot = 1)) OR ((k = Ast.NArm) & (slot = 1))
      OR ((k = Ast.NWhile) & (slot = 1)) OR ((k = Ast.NRepeat) & (slot = 0))
      OR ((k = Ast.NFor) & (slot = 3)) THEN result := 1
  ELSIF (k = Ast.NCase) & (slot = 2) THEN result := 2
  ELSIF (k = Ast.NIf) & (slot = 2) THEN result := 3
  END;
  ASSERT((result >= 0) & (result <= 3), 60);
  RETURN result
END Wrap;

(*@ purpose: Дописать дочерний список ячейки slot узла n вида k с обёрткой по Wrap.
    pre 20: t # NIL
    pre 21: Ast.IsNode(t, n)
    pre 22: Strings.Length(s) < LEN(s)
    variant: n
    modifies: s
*)
PROCEDURE Slot(t: Ast.Tree; n, k, slot: INTEGER; VAR s: ARRAY OF CHAR);
  VAR w, c: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(Ast.IsNode(t, n), 21);
  ASSERT(Strings.Length(s) < LEN(s), 22);
  c := Ast.Child(t, n, slot);
  w := Wrap(k, slot);
  IF (w = 0) OR (w = 3) & (c = Ast.NoNode) THEN List(t, n, c, s)
  ELSE
    Put(s, " ");
    IF w = 2 THEN Open(s, "else") ELSE Open(s, "seq") END;
    List(t, n, c, s);
    Put(s, ")")
  END
END Slot;

(*@ purpose: Дописать представление узла n.
    pre 20: t # NIL
    pre 21: Strings.Length(s) < LEN(s)
    variant: n
    modifies: s
*)
PROCEDURE Show(t: Ast.Tree; n: INTEGER; VAR s: ARRAY OF CHAR);
  VAR k, c, i: INTEGER;
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(Strings.Length(s) < LEN(s), 21);
  IF ~Ast.IsNode(t, n) THEN
    Put(s, "?")
  ELSE
    k := Ast.Kind(t, n);
    IF k = Ast.NIdent THEN
      c := Ast.Child(t, n, 0);
      IF c # Ast.NoNode THEN Show(t, c, s); Put(s, ".") END;
      PutStr(t, Ast.Str(t, n), s)
    ELSIF k = Ast.NIntLit THEN PutInt(s, Ast.Val(t, n))
    ELSIF k = Ast.NRealLit THEN PutStr(t, Ast.Str(t, n), s)
    ELSIF k = Ast.NCharLit THEN Put(s, "#"); PutInt(s, Ast.Val(t, n))
    ELSIF k = Ast.NStringLit THEN Put(s, '"'); PutStr(t, Ast.Str(t, n), s); Put(s, '"')
    ELSIF k = Ast.NNil THEN Put(s, "nil")
    ELSE
      Head(t, n, k, s);
      FOR i := 0 TO Ast.Children - 1 DO Slot(t, n, k, i, s) END;
      IF k = Ast.NSelect THEN Put(s, " "); PutStr(t, Ast.Str(t, n), s) END;
      Put(s, ")")
    END
  END
END Show;

(*@ purpose: Записать в s представление узла n.
    pre 20: t # NIL
    pre 21: LEN(s) >= 2
    post 60: Strings.Length(s) < LEN(s)
    modifies: s
    example: для узла NNil Render даёт s = "nil"
*)
PROCEDURE Render*(t: Ast.Tree; n: INTEGER; VAR s: ARRAY OF CHAR);
BEGIN
  ASSERT(t # NIL, 20);
  ASSERT(LEN(s) >= 2, 21);
  s[0] := 0X;
  Show(t, n, s);
  ASSERT(Strings.Length(s) < LEN(s), 60)
END Render;

END AstShow.
