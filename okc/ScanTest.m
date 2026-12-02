(*@ module: ScanTest
    kind: test
    purpose: Тесты контракта Scan.
*)
MODULE ScanTest;

IMPORT Diag, Out, Scan, Strings;

VAR
  d: Diag.List;
  sc: Scan.Scanner;
  k, i, prev: INTEGER;
  big: ARRAY 5000 OF CHAR;

(*@ purpose: Начать разбор text с новым списком диагностик; знак ` в text заменяется на 0AX.
    modifies: state
*)
PROCEDURE Start(text: ARRAY OF CHAR);
  VAR j: INTEGER;
BEGIN
  FOR j := 0 TO LEN(text) - 1 DO
    IF text[j] = "`" THEN text[j] := 0AX END
  END;
  d := Diag.New();
  sc := Scan.New(text, d)
END Start;

(*@ purpose: Проверить вид текущей лексемы и перейти к следующей, если это не конец.
    modifies: state
*)
PROCEDURE Expect(kind: INTEGER);
BEGIN
  ASSERT(Scan.Kind(sc) = kind);
  IF kind # Scan.Eof THEN Scan.Next(sc, d) END
END Expect;

(*@ purpose: Проверить вид и текст текущей лексемы и перейти к следующей.
    modifies: state
*)
PROCEDURE ExpectLex(kind: INTEGER; lex: ARRAY OF CHAR);
  VAR t: ARRAY 64 OF CHAR;
BEGIN
  ASSERT(Scan.Kind(sc) = kind);
  Scan.GetLexeme(sc, t);
  ASSERT(t = lex);
  ASSERT(Scan.LexemeLength(sc) = Strings.Length(lex));
  Scan.Next(sc, d)
END ExpectLex;

(*@ purpose: Проверить лексему Int или Char с данным значением и перейти к следующей.
    modifies: state
*)
PROCEDURE ExpectVal(kind: INTEGER; val: LONGINT);
BEGIN
  ASSERT(Scan.Kind(sc) = kind);
  ASSERT(Scan.IntValue(sc) = val);
  Scan.Next(sc, d)
END ExpectVal;

(*@ purpose: Проверить, что text даёт ошибочную лексему, ошибку в списке и затем конец.
    modifies: state
*)
PROCEDURE ExpectIllegal(text: ARRAY OF CHAR);
BEGIN
  Start(text);
  ASSERT(Scan.Kind(sc) = Scan.Illegal);
  ASSERT(Diag.Errors(d) = 1);
  Scan.Next(sc, d);
  ASSERT(Scan.Kind(sc) = Scan.Eof)
END ExpectIllegal;

BEGIN
  (* пустой текст *)
  Start("");
  ASSERT(Scan.Kind(sc) = Scan.Eof);
  ASSERT(Scan.Size(sc) = 0);
  ASSERT(Scan.Offset(sc) = 0);
  ASSERT(Scan.LexemeLength(sc) = 0);
  ASSERT(Diag.Errors(d) = 0);

  (* только пробельные знаки *)
  Start("  `	`  ");
  Expect(Scan.Eof);
  ASSERT(Scan.Offset(sc) = Scan.Size(sc));

  (* простой модуль *)
  Start("MODULE M; END M.");
  ExpectLex(Scan.KwModule, "MODULE");
  ExpectLex(Scan.Ident, "M");
  Expect(Scan.Semicolon);
  Expect(Scan.KwEnd);
  ExpectLex(Scan.Ident, "M");
  Expect(Scan.Dot);
  Expect(Scan.Eof);
  ASSERT(Diag.Errors(d) = 0);

  (* операции и разделители *)
  Start("+ - * / ~ & . , ; | ( ) [ ] { } := ^ = # < <= > >= .. :");
  FOR k := Scan.Plus TO Scan.Colon DO Expect(k) END;
  Expect(Scan.Eof);

  (* слитное написание *)
  Start("a:=b[i]^.f(x)<=y..z");
  Expect(Scan.Ident); Expect(Scan.Becomes); Expect(Scan.Ident); Expect(Scan.LBrack);
  Expect(Scan.Ident); Expect(Scan.RBrack); Expect(Scan.Caret); Expect(Scan.Dot);
  Expect(Scan.Ident); Expect(Scan.LParen); Expect(Scan.Ident); Expect(Scan.RParen);
  Expect(Scan.Leq); Expect(Scan.Ident); Expect(Scan.Upto); Expect(Scan.Ident);
  Expect(Scan.Eof);

  (* все ключевые слова по порядку кодов *)
  Start("ARRAY BEGIN BY CASE CONST DIV DO ELSE ELSIF END EXIT FOR IF IMPORT IN IS LOOP MOD");
  FOR k := Scan.KwArray TO Scan.KwMod DO Expect(k) END;
  Expect(Scan.Eof);
  Start("MODULE NIL OF OR POINTER PROCEDURE RECORD REPEAT RETURN THEN TO TYPE UNTIL VAR");
  FOR k := Scan.KwModule TO Scan.KwVar DO Expect(k) END;
  Expect(Scan.Eof);
  Start("WHILE WITH");
  Expect(Scan.KwWhile); Expect(Scan.KwWith); Expect(Scan.Eof);

  (* похожие на ключевые слова идентификаторы *)
  Start("array Module BEGINx TRUE x1 _");
  ExpectLex(Scan.Ident, "array");
  ExpectLex(Scan.Ident, "Module");
  ExpectLex(Scan.Ident, "BEGINx");
  ExpectLex(Scan.Ident, "TRUE");
  ExpectLex(Scan.Ident, "x1");
  ASSERT(Scan.Kind(sc) = Scan.Illegal);

  (* числа *)
  Start("0 123 0FFH 41X 0AX 2147483648 9223372036854775807");
  ExpectVal(Scan.Int, 0);
  ExpectVal(Scan.Int, 123);
  ExpectVal(Scan.Int, 255);
  ExpectVal(Scan.Char, 65);
  ExpectVal(Scan.Char, 10);
  ExpectVal(Scan.Int, 2147483648);
  ExpectVal(Scan.Int, MAX(LONGINT));
  Expect(Scan.Eof);
  ASSERT(Diag.Errors(d) = 0);
  Start("1.5 1.5E3 2.0D-2 1.E+1 1.");
  ExpectLex(Scan.Real, "1.5");
  ExpectLex(Scan.Real, "1.5E3");
  ExpectLex(Scan.Real, "2.0D-2");
  ExpectLex(Scan.Real, "1.E+1");
  ExpectLex(Scan.Real, "1.");
  Expect(Scan.Eof);

  (* диапазон: точка после числа не делает его вещественным *)
  Start("1..5");
  ExpectVal(Scan.Int, 1);
  Expect(Scan.Upto);
  ExpectVal(Scan.Int, 5);
  Expect(Scan.Eof);

  (* строки *)
  Start("'abc'");
  ExpectLex(Scan.String, "abc");
  Expect(Scan.Eof);
  Start('"x y"');
  ExpectLex(Scan.String, "x y");
  Start("''");
  ExpectLex(Scan.String, "");
  Start("'(* not a comment *)'");
  ExpectLex(Scan.String, "(* not a comment *)");

  (* комментарии и аннотации *)
  Start("(* a (* b *) c *) X");
  ExpectLex(Scan.Ident, "X");
  Expect(Scan.Eof);
  Start("(*@ pre 20: x *)Y");
  ExpectLex(Scan.Annotation, " pre 20: x ");
  ExpectLex(Scan.Ident, "Y");
  Start("(*@ a (* b *) c *)");
  ExpectLex(Scan.Annotation, " a (* b *) c ");
  Expect(Scan.Eof);
  Start("(* x *)(*@*)");
  ExpectLex(Scan.Annotation, "");
  Expect(Scan.Eof);
  Start("(**)");
  Expect(Scan.Eof);
  ASSERT(Diag.Errors(d) = 0);

  (* позиции *)
  Start("a`  b");
  ASSERT((Scan.Line(sc) = 1) & (Scan.Col(sc) = 1) & (Scan.Offset(sc) = 0));
  Scan.Next(sc, d);
  ASSERT((Scan.Line(sc) = 2) & (Scan.Col(sc) = 3) & (Scan.Offset(sc) = 4));
  Start("(* `` *) x");
  ASSERT((Scan.Line(sc) = 3) & (Scan.Col(sc) = 5));

  (* смещения строго растут, у Eof смещение равно длине текста *)
  Start("PROCEDURE P*(VAR a: ARRAY OF CHAR); BEGIN a[0] := 0X END P;");
  prev := -1;
  WHILE Scan.Kind(sc) # Scan.Eof DO
    ASSERT(Scan.Offset(sc) > prev);
    prev := Scan.Offset(sc);
    Scan.Next(sc, d)
  END;
  ASSERT(Scan.Offset(sc) = Scan.Size(sc));
  ASSERT(Diag.Errors(d) = 0);

  (* ошибки *)
  ExpectIllegal("$");
  ExpectIllegal("'abc");
  ExpectIllegal("'ab`c'");
  ExpectIllegal("99999999999999999999");
  ExpectIllegal("0FFFFFFFFFFFFFFFFH");
  ExpectIllegal("0FF");
  ExpectIllegal("100X");
  big[0] := CHR(200); big[1] := 0X;
  ExpectIllegal(big);

  (* незакрытый комментарий: ошибка и конец текста *)
  Start("x (* abc");
  Expect(Scan.Ident);
  ASSERT(Scan.Kind(sc) = Scan.Eof);
  ASSERT(Diag.Errors(d) = 1);

  (* после ошибочной лексемы разбор продолжается *)
  Start("a $ b");
  Expect(Scan.Ident);
  Expect(Scan.Illegal);
  Expect(Scan.Ident);
  Expect(Scan.Eof);
  ASSERT(Diag.Errors(d) = 1);

  (* слишком длинный идентификатор *)
  FOR i := 0 TO LEN(big) - 2 DO big[i] := "a" END;
  big[LEN(big) - 1] := 0X;
  ExpectIllegal(big);

  Out.String("ScanTest: OK"); Out.Ln
END ScanTest.
