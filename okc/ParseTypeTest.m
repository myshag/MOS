(*@ module: ParseTypeTest
    kind: test
    purpose: Тесты контракта ParseType.
*)
MODULE ParseTypeTest;

IMPORT Ast, AstShow, Diag, Out, ParseType, PState, Scan, Strings;

VAR
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  s: ARRAY 4096 OF CHAR;
  text: ARRAY 4096 OF CHAR;
  root, a, b, first, last, i: INTEGER;

(*@ purpose: Начать разбор src с новыми деревом и диагностиками.
    modifies: state
*)
PROCEDURE Start(src: ARRAY OF CHAR);
BEGIN
  t := Ast.New();
  d := Diag.New();
  p := PState.New(src, t, d)
END Start;

(*@ purpose: Проверить, что тип src разобран до конца текста и даёт представление expected.
    modifies: state
*)
PROCEDURE Check(src, expected: ARRAY OF CHAR);
BEGIN
  Start(src);
  root := ParseType.Type(p);
  ASSERT(~PState.Failed(p));
  ASSERT(PState.Kind(p) = Scan.Eof);
  ASSERT(Diag.Errors(d) = 0);
  AstShow.Render(t, root, s);
  ASSERT(s = expected)
END Check;

(*@ purpose: Проверить, что разбор типа src остановлен ровно одной ошибкой.
    modifies: state
*)
PROCEDURE Fails(src: ARRAY OF CHAR);
BEGIN
  Start(src);
  root := ParseType.Type(p);
  ASSERT(PState.Failed(p));
  ASSERT(Diag.Errors(d) = 1)
END Fails;

(*@ purpose: Проверить Fails и позицию ошибки (line, col).
    modifies: state
*)
PROCEDURE FailsAt(src: ARRAY OF CHAR; line, col: INTEGER);
BEGIN
  Fails(src);
  ASSERT((Diag.Line(d, 0) = line) & (Diag.Col(d, 0) = col))
END FailsAt;

(*@ purpose: Проверить, что формальные параметры src дают представления params и result.
    modifies: state
*)
PROCEDURE CheckPars(src, params, result: ARRAY OF CHAR);
  VAR pa, re: INTEGER; buf: ARRAY 512 OF CHAR;
BEGIN
  Start(src);
  ParseType.FormalPars(p, pa, re);
  ASSERT(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  buf[0] := 0X;
  WHILE pa # Ast.NoNode DO
    AstShow.Render(t, pa, s);
    IF buf[0] # 0X THEN Strings.Append(" ", buf) END;
    Strings.Append(s, buf);
    pa := Ast.Next(t, pa)
  END;
  ASSERT(buf = params);
  AstShow.Render(t, re, s);
  IF re = Ast.NoNode THEN s[0] := 0X END;
  ASSERT(s = result)
END CheckPars;

BEGIN
  (* имена *)
  Check("INTEGER", "INTEGER");
  Check("M.T", "M.T");

  (* массивы *)
  Check("ARRAY 10 OF INTEGER", "(array 10 INTEGER)");
  Check("ARRAY OF CHAR", "(array CHAR)");
  Check("ARRAY 3, 4 OF REAL", "(array 3 4 REAL)");
  Check("ARRAY N + 1 OF ARRAY 2 OF T", "(array (+ N 1) (array 2 T))");
  Check("ARRAY OF ARRAY OF CHAR", "(array (array CHAR))");

  (* указатели *)
  Check("POINTER TO T", "(pointer T)");
  Check("POINTER TO RECORD a: T END", "(pointer (record (field a T)))");
  Check("POINTER TO POINTER TO M.T", "(pointer (pointer M.T))");

  (* записи *)
  Check("RECORD END", "(record)");
  Check("RECORD x*, y: INTEGER; z: T END",
    "(record (field x* INTEGER) (field y INTEGER) (field z T))");
  Check("RECORD a: T; END", "(record (field a T))");
  Check("RECORD ; a: T; ; b: U END", "(record (field a T) (field b U))");
  Check("RECORD p: POINTER TO RECORD q: T END END",
    "(record (field p (pointer (record (field q T)))))");
  Check("RECORD f: PROCEDURE (x: T) END", "(record (field f (proc (param x T))))");

  (* процедурные типы *)
  Check("PROCEDURE", "(proc)");
  Check("PROCEDURE ()", "(proc)");
  Check("PROCEDURE (x: INTEGER)", "(proc (param x INTEGER))");
  Check("PROCEDURE (a, b: T; VAR c: ARRAY OF CHAR): BOOLEAN",
    "(proc (param a T) (param b T) (var c (array CHAR)) BOOLEAN)");
  Check("PROCEDURE (): M.T", "(proc M.T)");

  (* общий узел типа у группы имён *)
  Start("RECORD x, y: INTEGER END");
  root := ParseType.Type(p);
  a := Ast.Child(t, root, 0);
  b := Ast.Next(t, a);
  ASSERT((Ast.Kind(t, a) = Ast.NField) & (Ast.Kind(t, b) = Ast.NField));
  ASSERT(Ast.Child(t, a, 0) = Ast.Child(t, b, 0));
  ASSERT(Ast.Child(t, a, 0) < a);
  ASSERT((Ast.Line(t, a) = 1) & (Ast.Col(t, a) = 8) & (Ast.Col(t, b) = 11));
  ASSERT(Ast.Val(t, a) = 0);
  Ast.GetString(t, Ast.Str(t, a), s); ASSERT(s = "x");

  (* позиции: узел типа -- в ключевом слове *)
  Start("  POINTER TO T");
  root := ParseType.Type(p);
  ASSERT((Ast.Kind(t, root) = Ast.NPointerType) & (Ast.Col(t, root) = 3));

  (* глубокая вложенность *)
  text[0] := 0X;
  FOR i := 1 TO 200 DO Strings.Append("POINTER TO ", text) END;
  Strings.Append("T", text);
  Start(text);
  root := ParseType.Type(p);
  ASSERT(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  ASSERT(Ast.Count(t) = 202);

  (* Group *)
  Start("a*, b: T; c: U");
  first := Ast.NoNode; last := Ast.NoNode;
  ParseType.Group(p, Ast.NVarDecl, 0, first, last);
  ASSERT(~PState.Failed(p) & (PState.Kind(p) = Scan.Semicolon));
  ASSERT((Ast.Kind(t, first) = Ast.NVarDecl) & (Ast.Val(t, first) = 1));
  ASSERT(Ast.Next(t, first) = last);
  ASSERT(Ast.Val(t, last) = 0);
  ASSERT(PState.Accept(p, Scan.Semicolon));
  ParseType.Group(p, Ast.NVarDecl, 0, first, last);
  ASSERT(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  ASSERT(Ast.Next(t, Ast.Next(t, first)) = last);
  Ast.GetString(t, Ast.Str(t, last), s); ASSERT(s = "c");
  Start("v: T");
  first := Ast.NoNode; last := Ast.NoNode;
  ParseType.Group(p, Ast.NParam, 1, first, last);
  ASSERT((first = last) & (Ast.Val(t, first) = 1) & (Ast.Kind(t, first) = Ast.NParam));

  (* FormalPars *)
  CheckPars("", "", "");
  CheckPars("()", "", "");
  CheckPars("(x: T)", "(param x T)", "");
  CheckPars("(x: T; VAR y: U): R", "(param x T) (var y U)", "R");
  Start("x");
  ParseType.FormalPars(p, a, b);
  ASSERT((a = Ast.NoNode) & (b = Ast.NoNode) & (PState.Kind(p) = Scan.Ident));
  ASSERT(~PState.Failed(p));

  (* предел числа имён в группе *)
  text[0] := 0X;
  FOR i := 1 TO ParseType.MaxNames - 1 DO Strings.Append("a, ", text) END;
  Strings.Append("a: T", text);
  Start(text);
  first := Ast.NoNode; last := Ast.NoNode;
  ParseType.Group(p, Ast.NVarDecl, 0, first, last);
  ASSERT(~PState.Failed(p));
  text[0] := 0X;
  FOR i := 1 TO ParseType.MaxNames DO Strings.Append("a, ", text) END;
  Strings.Append("a: T", text);
  Start(text);
  first := Ast.NoNode; last := Ast.NoNode;
  ParseType.Group(p, Ast.NVarDecl, 0, first, last);
  ASSERT(PState.Failed(p) & (Diag.Errors(d) = 1));

  (* ошибки *)
  Fails("");
  Fails("1");
  Fails("ARRAY OF");
  Fails("ARRAY 3 INTEGER");
  Fails("ARRAY 3, OF T");
  Fails("ARRAY");
  Fails("POINTER T");
  Fails("POINTER TO");
  Fails("RECORD a: T");
  Fails("RECORD x T END");
  Fails("RECORD : T END");
  Fails("RECORD a, : T END");
  Fails("RECORD a: END");
  Fails("RECORD (B) END");
  Fails("RECORD x-: T END");
  Fails("PROCEDURE (x)");
  Fails("PROCEDURE (x: )");
  Fails("PROCEDURE (x: T");
  Fails("PROCEDURE (x: T;)");
  Fails("PROCEDURE (): ");
  Fails("PROCEDURE (): 1");
  Fails("PROCEDURE (x*: T)");
  Fails("PROCEDURE (VAR VAR x: T)");
  Fails("$");
  Fails("ARRAY 3 OF $");
  FailsAt("", 1, 1);
  FailsAt("POINTER T", 1, 9);
  FailsAt("RECORD (B) END", 1, 8);
  FailsAt("RECORD x-: T END", 1, 9);
  FailsAt("PROCEDURE (x*: T)", 1, 13);

  (* после остановки всё тихо *)
  Start("POINTER T");
  root := ParseType.Type(p);
  ASSERT(PState.Failed(p) & (Diag.Errors(d) = 1));
  root := ParseType.Type(p);
  first := Ast.NoNode; last := Ast.NoNode;
  ParseType.Group(p, Ast.NField, 0, first, last);
  ParseType.FormalPars(p, a, b);
  ASSERT(Diag.Errors(d) = 1);
  ASSERT((first = Ast.NoNode) & (last = Ast.NoNode));

  Out.String("ParseTypeTest: OK"); Out.Ln
END ParseTypeTest.
