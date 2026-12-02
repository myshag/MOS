(*@ module: AnnotTest
    kind: test
    purpose: Тесты контракта Annot.
*)
MODULE AnnotTest;

IMPORT Annot, Diag, Out, Strings;

VAR
  d: Diag.List;
  a: Annot.Annotation;
  s: ARRAY 4096 OF CHAR;
  i: INTEGER;

(*@ purpose: Разобрать text с новым списком диагностик;
      знак ` заменяется на 0AX, знак ~ на 9X.
    modifies: state
*)
PROCEDURE Parse(text: ARRAY OF CHAR);
  VAR j: INTEGER;
BEGIN
  FOR j := 0 TO LEN(text) - 1 DO
    IF text[j] = "`" THEN text[j] := 0AX ELSIF text[j] = "~" THEN text[j] := 9X END
  END;
  d := Diag.New();
  a := Annot.Parse(text, 10, 7, d)
END Parse;

(*@ purpose: Разобрать склейку t1 и t2 (для длинных текстов).
    modifies: state
*)
PROCEDURE Parse2(t1, t2: ARRAY OF CHAR);
  VAR buf: ARRAY 512 OF CHAR;
BEGIN
  COPY(t1, buf);
  Strings.Append(t2, buf);
  Parse(buf)
END Parse2;

(*@ purpose: Проверить вид, код и текст клаузы номер i.
    modifies: -
*)
PROCEDURE Clause(i, kind, code: INTEGER; text: ARRAY OF CHAR);
  VAR t: ARRAY 4096 OF CHAR;
BEGIN
  ASSERT(i < Annot.Count(a));
  ASSERT(Annot.Kind(a, i) = kind);
  ASSERT(Annot.Code(a, i) = code);
  Annot.GetText(a, i, t);
  ASSERT(t = text);
  ASSERT(Annot.TextLength(a, i) = Strings.Length(text))
END Clause;

(*@ purpose: Проверить, что разбор text дал ровно n ошибок и k клауз.
    modifies: state
*)
PROCEDURE Check(text: ARRAY OF CHAR; k, n: INTEGER);
BEGIN
  Parse(text);
  ASSERT(Annot.Count(a) = k);
  ASSERT(Diag.Errors(d) = n)
END Check;

BEGIN
  (* заголовок модуля: позиции и сжатые пробелы *)
  Parse(" module: IntStack`    kind: adt`    purpose: Stack  of~~ints.`    invariant 100: Valid`");
  ASSERT(Diag.Errors(d) = 0);
  ASSERT(Annot.Count(a) = 4);
  Clause(0, Annot.KModule, Annot.NoCode, "IntStack");
  Clause(1, Annot.KKind, Annot.NoCode, "adt");
  Clause(2, Annot.KPurpose, Annot.NoCode, "Stack of ints.");
  Clause(3, Annot.KInvariant, 100, "Valid");
  ASSERT((Annot.Line(a, 0) = 10) & (Annot.Col(a, 0) = 8));
  ASSERT((Annot.Line(a, 1) = 11) & (Annot.Col(a, 1) = 5));
  ASSERT((Annot.Line(a, 3) = 13) & (Annot.Col(a, 3) = 5));
  ASSERT(Annot.TextLength(a, 2) = 14);

  (* контракт процедуры: коды, черта, продолжение строк *)
  Parse2(" purpose: Put x.`    pre 20: a >= 0`      & b >= 0`    pre 21: s # NIL`",
    "    post -: text`    modifies: s^");
  ASSERT(Diag.Errors(d) = 0);
  ASSERT(Annot.Count(a) = 5);
  Clause(1, Annot.KPre, 20, "a >= 0 & b >= 0");
  Clause(2, Annot.KPre, 21, "s # NIL");
  Clause(3, Annot.KPost, Annot.Dash, "text");
  Clause(4, Annot.KModifies, Annot.NoCode, "s^");

  (* имя у old; пробелы перед двоеточием; табуляция как пробел *)
  Parse(" old oldSize: Size(s)`~old x : 1`pre 20 : y");
  ASSERT(Diag.Errors(d) = 0);
  Clause(0, Annot.KOld, Annot.NoCode, "Size(s)");
  Annot.GetName(a, 0, s);
  ASSERT(s = "oldSize");
  Annot.GetName(a, 1, s);
  ASSERT(s = "x");
  Clause(2, Annot.KPre, 20, "y");
  Annot.GetName(a, 2, s);
  ASSERT(s = "");

  (* двоеточия и слова-ключи внутри текста *)
  Parse(" example: Push(s, 7) on empty s: Size(s) = 1`  and note that pre is fine");
  ASSERT(Diag.Errors(d) = 0);
  ASSERT(Annot.Count(a) = 1);
  Clause(0, Annot.KExample, Annot.NoCode,
    "Push(s, 7) on empty s: Size(s) = 1 and note that pre is fine");

  (* форма цикла *)
  Parse(" invariant -: x >= 0; y >= 0`variant: y`");
  ASSERT(Diag.Errors(d) = 0);
  Clause(0, Annot.KInvariant, Annot.Dash, "x >= 0; y >= 0");
  Clause(1, Annot.KVariant, Annot.NoCode, "y");

  (* все ключи *)
  Parse2("module: a`kind: a`purpose: a`invariant 1: a`pre 1: a`post 1: a`",
    "old n: a`modifies: a`example: a`variant: a`note: a");
  ASSERT(Diag.Errors(d) = 0);
  FOR i := 0 TO Annot.MaxKind - 1 DO ASSERT(Annot.Kind(a, i) = i + 1) END;

  (* Find *)
  Parse(" kind: a`pre 20: x`pre 21: y`post 60: z");
  ASSERT(Annot.Find(a, Annot.KPre, 0) = 1);
  ASSERT(Annot.Find(a, Annot.KPre, 2) = 2);
  ASSERT(Annot.Find(a, Annot.KPre, 3) = -1);
  ASSERT(Annot.Find(a, Annot.KOld, 0) = -1);
  ASSERT(Annot.Find(a, Annot.KPost, 0) = 3);

  (* кириллица как байты текста *)
  Parse(" purpose: Разбор  текста.");
  Clause(0, Annot.KPurpose, Annot.NoCode, "Разбор текста.");

  (* пустая аннотация *)
  Check("", 0, 1);
  Check(" `  ~ ", 0, 1);

  (* первая строка не клауза *)
  Check(" hello world", 0, 1);
  Check(" prefix: x", 0, 1);
  Parse(" hello`kind: a");
  ASSERT(Annot.Count(a) = 1);
  ASSERT(Diag.Errors(d) = 1);
  ASSERT((Diag.Line(d, 0) = 10) & (Diag.Col(d, 0) = 8));

  (* ошибки в заголовке клаузы: клауза сохраняется, ошибка одна *)
  Parse("`  pre: x");
  ASSERT(Annot.Count(a) = 1);
  ASSERT(Diag.Errors(d) = 1);
  ASSERT((Diag.Line(d, 0) = 11) & (Diag.Col(d, 0) = 3));
  Check(" post: x", 1, 1);
  Check(" invariant: x", 1, 1);
  Check(" old: x", 1, 1);
  Check(" module 5: M", 1, 1);
  Check(" kind -: M", 1, 1);
  Check(" purpose x: M", 1, 1);
  Check(" old 5: x", 1, 1);
  Check(" pre x: y", 1, 1);

  (* пустой текст клаузы *)
  Check(" pre 20:", 1, 1);
  Check(" purpose:`  ", 1, 1);
  Check(" pre 20:`post 60: x", 2, 1);

  (* границы кода и имени *)
  Parse(" pre 999999: x");
  ASSERT(Diag.Errors(d) = 0);
  Clause(0, Annot.KPre, Annot.MaxCode, "x");
  Parse(" pre 0: x");
  Clause(0, Annot.KPre, 0, "x");
  Check(" pre 1000000: x", 1, 1);
  Check(" pre 99999999999999999999: x", 1, 1);
  Parse(" old abcdefghijklmnopqrstuvwxyzabcde: x");
  ASSERT(Diag.Errors(d) = 0);
  Check(" old abcdefghijklmnopqrstuvwxyzabcdef: x", 1, 1);

  (* переполнение числа клауз *)
  d := Diag.New();
  FOR i := 0 TO Annot.MaxClauses DO
    s[8 * i] := "n"; s[8 * i + 1] := "o"; s[8 * i + 2] := "t"; s[8 * i + 3] := "e";
    s[8 * i + 4] := ":"; s[8 * i + 5] := "x"; s[8 * i + 6] := 0AX; s[8 * i + 7] := " "
  END;
  s[8 * (Annot.MaxClauses + 1)] := 0X;
  a := Annot.Parse(s, 1, 1, d);
  ASSERT(Annot.Count(a) = Annot.MaxClauses);
  ASSERT(Diag.Errors(d) = 1);
  FOR i := 0 TO Annot.MaxClauses - 1 DO ASSERT(Annot.Kind(a, i) = Annot.KNote) END;

  (* последняя клауза без перевода строки и с переводом *)
  Check(" kind: a", 1, 0);
  Check(" kind: a`", 1, 0);
  Check("kind: a`kind: b`", 2, 0);

  Out.String("AnnotTest: OK"); Out.Ln
END AnnotTest.
