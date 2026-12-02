(*@ module: Scan
    kind: adt
    purpose: Разбиение исходного текста Оберона-2 на лексемы.
    invariant 100: Valid
    note: Лексика -- полный Оберон-2, чтобы линтер мог сообщать о запрещённых словах
      (LOOP, WITH и т. п.). Комментарии вкладываются и пропускаются; комментарий, у которого
      сразу за открывающей скобкой стоит @, выдаётся лексемой Annotation.
      Позиции считаются в байтах.
*)
MODULE Scan;

IMPORT Diag, Strings;

CONST
  MaxLexeme* = 4096;  (* размер буфера текста лексемы, включая 0X *)

  (* виды лексем *)
  Eof* = 0;           (* конец текста *)
  Illegal* = 1;       (* ошибочная лексема; диагностика уже добавлена *)
  Ident* = 2;
  Int* = 3;           (* целое: 123 или 0FFH *)
  Real* = 4;          (* вещественное: 1.5, 1.5E3, 1.5D3 *)
  Char* = 5;          (* код знака: 41X *)
  String* = 6;        (* строка в "" или ''; текст лексемы -- без кавычек *)
  Annotation* = 7;    (* аннотация; текст лексемы -- без скобок комментария и знака @ *)

  (* операции и разделители *)
  Plus* = 10; Minus* = 11; Times* = 12; Slash* = 13; Tilde* = 14; And* = 15;
  Dot* = 16; Comma* = 17; Semicolon* = 18; Bar* = 19; LParen* = 20; RParen* = 21;
  LBrack* = 22; RBrack* = 23; LBrace* = 24; RBrace* = 25; Becomes* = 26; Caret* = 27;
  Eql* = 28; Neq* = 29; Lss* = 30; Leq* = 31; Gtr* = 32; Geq* = 33; Upto* = 34;
  Colon* = 35;

  (* ключевые слова *)
  KwArray* = 40; KwBegin* = 41; KwBy* = 42; KwCase* = 43; KwConst* = 44; KwDiv* = 45;
  KwDo* = 46; KwElse* = 47; KwElsif* = 48; KwEnd* = 49; KwExit* = 50; KwFor* = 51;
  KwIf* = 52; KwImport* = 53; KwIn* = 54; KwIs* = 55; KwLoop* = 56; KwMod* = 57;
  KwModule* = 58; KwNil* = 59; KwOf* = 60; KwOr* = 61; KwPointer* = 62;
  KwProcedure* = 63; KwRecord* = 64; KwRepeat* = 65; KwReturn* = 66; KwThen* = 67;
  KwTo* = 68; KwType* = 69; KwUntil* = 70; KwVar* = 71; KwWhile* = 72; KwWith* = 73;

  MaxKind* = 73;      (* наибольший код вида лексемы *)

TYPE
  Scanner* = POINTER TO ScannerDesc;
  Text = POINTER TO ARRAY OF CHAR;
  ScannerDesc = RECORD
    src: Text;                        (* исходный текст; src[size] = 0X *)
    size: INTEGER;                    (* длина текста без 0X *)
    pos: INTEGER;                     (* индекс первого непрочитанного знака *)
    line, col: INTEGER;               (* позиция src[pos] *)
    kind: INTEGER;                    (* вид текущей лексемы *)
    offset: INTEGER;                  (* индекс начала текущей лексемы *)
    tokLine, tokCol: INTEGER;         (* позиция начала текущей лексемы *)
    lexLen: INTEGER;                  (* длина текста лексемы *)
    lex: ARRAY MaxLexeme OF CHAR;     (* текст лексемы с 0X *)
    intVal: LONGINT                   (* значение лексемы Int или Char *)
  END;

(*@ purpose: Инвариант типа: позиции в пределах текста, лексема согласована.
    modifies: -
*)
PROCEDURE Valid(s: Scanner): BOOLEAN;
BEGIN
  RETURN (s # NIL) & (s.src # NIL) & (s.size >= 0) & (LEN(s.src^) = s.size + 1)
    & (s.src[s.size] = 0X)
    & (s.offset >= 0) & (s.offset <= s.pos) & (s.pos <= s.size)
    & (s.line >= 1) & (s.col >= 1) & (s.tokLine >= 1) & (s.tokCol >= 1)
    & (s.kind >= Eof) & (s.kind <= MaxKind)
    & (s.lexLen >= 0) & (s.lexLen < MaxLexeme) & (s.lex[s.lexLen] = 0X)
    & (s.intVal >= 0)
END Valid;

(*@ purpose: Вид текущей лексемы.
    pre 20: s # NIL
    post 60: (result >= Eof) & (result <= MaxKind)
    modifies: -
    example: для текста "x" сразу после New: Kind(s) = Ident
*)
PROCEDURE Kind*(s: Scanner): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(FALSE, 127); result := 0;
  ASSERT((result >= Eof) & (result <= MaxKind), 60);
  RETURN result
END Kind;

(*@ purpose: Строка начала текущей лексемы (с 1).
    pre 20: s # NIL
    post 60: result >= 1
    modifies: -
    example: для текста "a" 0AX "  b" после одного Next: Line(s) = 2
*)
PROCEDURE Line*(s: Scanner): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(FALSE, 127); result := 0;
  ASSERT(result >= 1, 60);
  RETURN result
END Line;

(*@ purpose: Столбец начала текущей лексемы (с 1, в байтах).
    pre 20: s # NIL
    post 60: result >= 1
    modifies: -
    example: для текста "a" 0AX "  b" после одного Next: Col(s) = 3
*)
PROCEDURE Col*(s: Scanner): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(FALSE, 127); result := 0;
  ASSERT(result >= 1, 60);
  RETURN result
END Col;

(*@ purpose: Длина исходного текста в байтах.
    pre 20: s # NIL
    post 60: result >= 0
    modifies: -
    example: Size(New("ab", d)) = 2
*)
PROCEDURE Size*(s: Scanner): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(FALSE, 127); result := 0;
  ASSERT(result >= 0, 60);
  RETURN result
END Size;

(*@ purpose: Индекс начала текущей лексемы в тексте; у Eof он равен Size(s).
    pre 20: s # NIL
    post 60: (result >= 0) & (result <= Size(s))
    post 61: (Kind(s) # Eof) OR (result = Size(s))
    modifies: -
    example: для текста "  x" сразу после New: Offset(s) = 2
*)
PROCEDURE Offset*(s: Scanner): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(FALSE, 127); result := 0;
  ASSERT((result >= 0) & (result <= Size(s)), 60);
  ASSERT((Kind(s) # Eof) OR (result = Size(s)), 61);
  RETURN result
END Offset;

(*@ purpose: Длина текста текущей лексемы.
    pre 20: s # NIL
    post 60: (result >= 0) & (result < MaxLexeme)
    post 61: (Kind(s) # Eof) OR (result = 0)
    modifies: -
    example: для текста "'abc'" сразу после New: LexemeLength(s) = 3
*)
PROCEDURE LexemeLength*(s: Scanner): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(FALSE, 127); result := 0;
  ASSERT((result >= 0) & (result < MaxLexeme), 60);
  ASSERT((Kind(s) # Eof) OR (result = 0), 61);
  RETURN result
END LexemeLength;

(*@ purpose: Скопировать текст текущей лексемы в t.
    pre 20: s # NIL
    pre 21: LEN(t) > LexemeLength(s)
    post 60: Strings.Length(t) = LexemeLength(s)
    post -: t -- лексема как в тексте; у String без кавычек, у Annotation без скобок
      комментария и знака @; у Illegal -- прочитанная часть, возможно усечённая
    modifies: t
    example: для текста "MODULE" сразу после New: t = "MODULE"
*)
PROCEDURE GetLexeme*(s: Scanner; VAR t: ARRAY OF CHAR);
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(LEN(t) > LexemeLength(s), 21);
  ASSERT(FALSE, 127); t[0] := 0X;
  ASSERT(Strings.Length(t) = LexemeLength(s), 60)
END GetLexeme;

(*@ purpose: Значение текущей лексемы Int или Char.
    pre 20: s # NIL
    pre 21: (Kind(s) = Int) OR (Kind(s) = Char)
    post 60: result >= 0
    post 61: (Kind(s) # Char) OR (result <= 255)
    modifies: -
    example: для текста "0FFH": IntValue(s) = 255; для "41X": IntValue(s) = 65
*)
PROCEDURE IntValue*(s: Scanner): LONGINT;
  VAR result: LONGINT;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT((Kind(s) = Int) OR (Kind(s) = Char), 21);
  ASSERT(FALSE, 127); result := 0;
  ASSERT(result >= 0, 60);
  ASSERT((Kind(s) # Char) OR (result <= 255), 61);
  RETURN result
END IntValue;

(*@ purpose: Создать сканер текста src и прочитать первую лексему.
      Ошибки (недопустимый знак, незакрытая строка или комментарий, слишком большое число,
      слишком длинная лексема) добавляются в d как Diag.Error.
    pre 20: d # NIL
    pre 21: Strings.Length(src) < LEN(src)
    pre 22: Diag.Total(d) < MAX(INTEGER) - Strings.Length(src)
    old oldErrors: Diag.Errors(d)
    post 60: result # NIL
    post 61: Size(result) = Strings.Length(src)
    post 62: (Kind(result) # Illegal) OR (Diag.Errors(d) > oldErrors)
    post -: текущая лексема -- первая лексема src
    modifies: d^
    example: New("", d): Kind(s) = Eof, Diag.Errors(d) = 0
    example: New("$", d): Kind(s) = Illegal, Diag.Errors(d) = 1
*)
PROCEDURE New*(src: ARRAY OF CHAR; d: Diag.List): Scanner;
  VAR result: Scanner; oldErrors: INTEGER;
BEGIN
  ASSERT(d # NIL, 20);
  ASSERT(Strings.Length(src) < LEN(src), 21);
  ASSERT(Diag.Total(d) < MAX(INTEGER) - Strings.Length(src), 22);
  oldErrors := Diag.Errors(d);
  ASSERT(FALSE, 127); result := NIL;
  ASSERT(result # NIL, 60);
  ASSERT(Size(result) = Strings.Length(src), 61);
  ASSERT((Kind(result) # Illegal) OR (Diag.Errors(d) > oldErrors), 62);
  ASSERT(Valid(result), 100);
  RETURN result
END New;

(*@ purpose: Перейти к следующей лексеме.
    pre 20: s # NIL
    pre 21: d # NIL
    pre 22: Kind(s) # Eof
    pre 23: Diag.Total(d) < MAX(INTEGER) - Size(s)
    old oldOffset: Offset(s)
    old oldErrors: Diag.Errors(d)
    post 60: Offset(s) > oldOffset
    post 61: (Kind(s) # Illegal) OR (Diag.Errors(d) > oldErrors)
    post -: текущая лексема -- следующая за прежней; незакрытый комментарий даёт ошибку в d
      и лексему Eof
    modifies: s^, d^
    example: для текста "1..5": Int, Next, Upto, Next, Int, Next, Eof
*)
PROCEDURE Next*(s: Scanner; d: Diag.List);
  VAR oldOffset, oldErrors: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT(d # NIL, 21);
  ASSERT(Kind(s) # Eof, 22);
  ASSERT(Diag.Total(d) < MAX(INTEGER) - Size(s), 23);
  oldOffset := Offset(s);
  oldErrors := Diag.Errors(d);
  ASSERT(FALSE, 127);
  ASSERT(Offset(s) > oldOffset, 60);
  ASSERT((Kind(s) # Illegal) OR (Diag.Errors(d) > oldErrors), 61);
  ASSERT(Valid(s), 100)
END Next;

END Scan.
