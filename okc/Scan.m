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

(*@ purpose: Латинская буква.
    modifies: -
*)
PROCEDURE IsLetter(c: CHAR): BOOLEAN;
BEGIN
  RETURN (c >= "A") & (c <= "Z") OR (c >= "a") & (c <= "z")
END IsLetter;

(*@ purpose: Десятичная цифра.
    modifies: -
*)
PROCEDURE IsDigit(c: CHAR): BOOLEAN;
BEGIN
  RETURN (c >= "0") & (c <= "9")
END IsDigit;

(*@ purpose: Знак в позиции pos + k или 0X за концом текста.
    pre 20: k >= 0
    modifies: -
*)
PROCEDURE Peek(s: Scanner; k: INTEGER): CHAR;
  VAR result: CHAR;
BEGIN
  ASSERT(k >= 0, 20);
  IF s.pos + k < s.size THEN result := s.src[s.pos + k] ELSE result := 0X END;
  RETURN result
END Peek;

(*@ purpose: Сдвинуться на один знак, учитывая строку и столбец.
    pre 20: s.pos < s.size
    modifies: s^
*)
PROCEDURE Advance(s: Scanner);
BEGIN
  ASSERT(s.pos < s.size, 20);
  IF s.src[s.pos] = 0AX THEN INC(s.line); s.col := 1 ELSE INC(s.col) END;
  INC(s.pos)
END Advance;

(*@ purpose: Дописать c к тексту лексемы; если места нет, поднять long.
    modifies: s^, long
*)
PROCEDURE Append(s: Scanner; c: CHAR; VAR long: BOOLEAN);
  VAR full: BOOLEAN;
BEGIN
  full := s.lexLen >= MaxLexeme - 1;
  IF ~full THEN
    s.lex[s.lexLen] := c; INC(s.lexLen); s.lex[s.lexLen] := 0X
  END;
  long := long OR full
END Append;

(*@ purpose: Дописать текущий знак к лексеме и сдвинуться.
    pre 20: s.pos < s.size
    modifies: s^, long
*)
PROCEDURE Take(s: Scanner; VAR long: BOOLEAN);
BEGIN
  ASSERT(s.pos < s.size, 20);
  Append(s, s.src[s.pos], long);
  Advance(s)
END Take;

(*@ purpose: Объявить текущую лексему ошибочной; диагностика добавляется один раз.
    modifies: s^, d^
*)
PROCEDURE Fail(s: Scanner; d: Diag.List; msg: ARRAY OF CHAR);
BEGIN
  IF s.kind # Illegal THEN
    s.kind := Illegal;
    Diag.Add(d, Diag.Error, s.tokLine, s.tokCol, msg)
  END
END Fail;

(*@ purpose: Вид лексемы для слова w: ключевое слово или Ident.
    modifies: -
*)
PROCEDURE KeywordKind(w: ARRAY OF CHAR): INTEGER;
  VAR result: INTEGER;
BEGIN
  result := Ident;
  IF w = "ARRAY" THEN result := KwArray ELSIF w = "BEGIN" THEN result := KwBegin
  ELSIF w = "BY" THEN result := KwBy ELSIF w = "CASE" THEN result := KwCase
  ELSIF w = "CONST" THEN result := KwConst ELSIF w = "DIV" THEN result := KwDiv
  ELSIF w = "DO" THEN result := KwDo ELSIF w = "ELSE" THEN result := KwElse
  ELSIF w = "ELSIF" THEN result := KwElsif ELSIF w = "END" THEN result := KwEnd
  ELSIF w = "EXIT" THEN result := KwExit ELSIF w = "FOR" THEN result := KwFor
  ELSIF w = "IF" THEN result := KwIf ELSIF w = "IMPORT" THEN result := KwImport
  ELSIF w = "IN" THEN result := KwIn ELSIF w = "IS" THEN result := KwIs
  ELSIF w = "LOOP" THEN result := KwLoop ELSIF w = "MOD" THEN result := KwMod
  ELSIF w = "MODULE" THEN result := KwModule ELSIF w = "NIL" THEN result := KwNil
  ELSIF w = "OF" THEN result := KwOf ELSIF w = "OR" THEN result := KwOr
  ELSIF w = "POINTER" THEN result := KwPointer ELSIF w = "PROCEDURE" THEN result := KwProcedure
  ELSIF w = "RECORD" THEN result := KwRecord ELSIF w = "REPEAT" THEN result := KwRepeat
  ELSIF w = "RETURN" THEN result := KwReturn ELSIF w = "THEN" THEN result := KwThen
  ELSIF w = "TO" THEN result := KwTo ELSIF w = "TYPE" THEN result := KwType
  ELSIF w = "UNTIL" THEN result := KwUntil ELSIF w = "VAR" THEN result := KwVar
  ELSIF w = "WHILE" THEN result := KwWhile ELSIF w = "WITH" THEN result := KwWith
  END;
  RETURN result
END KeywordKind;

(*@ purpose: Прочитать идентификатор или ключевое слово.
    pre 20: IsLetter(s.src[s.pos])
    modifies: s^, d^
*)
PROCEDURE ReadIdent(s: Scanner; d: Diag.List);
  VAR long: BOOLEAN;
BEGIN
  ASSERT(IsLetter(s.src[s.pos]), 20);
  long := FALSE;
  (*@ invariant -: лексема -- прочитанная часть идентификатора
      variant: s.size - s.pos
  *)
  WHILE IsLetter(s.src[s.pos]) OR IsDigit(s.src[s.pos]) DO Take(s, long) END;
  IF long THEN Fail(s, d, "identifier too long") ELSE s.kind := KeywordKind(s.lex) END
END ReadIdent;

(*@ purpose: Вычислить значение первых n знаков лексемы в системе base.
    pre 20: (base = 10) OR (base = 16)
    pre 21: (n >= 0) & (n <= s.lexLen)
    post -: при переполнении LONGINT лексема объявлена ошибочной
    modifies: s^, d^
*)
PROCEDURE SetValue(s: Scanner; d: Diag.List; base, n: INTEGER);
  VAR i, digit: INTEGER; v: LONGINT; over: BOOLEAN; c: CHAR;
BEGIN
  ASSERT((base = 10) OR (base = 16), 20);
  ASSERT((n >= 0) & (n <= s.lexLen), 21);
  v := 0; over := FALSE; i := 0;
  (*@ invariant -: ~over => v = значение s.lex[0..i); v >= 0
      variant: n - i
  *)
  WHILE i < n DO
    c := s.lex[i];
    IF IsDigit(c) THEN digit := ORD(c) - ORD("0") ELSE digit := ORD(c) - ORD("A") + 10 END;
    IF v > (MAX(LONGINT) - digit) DIV base THEN over := TRUE ELSE v := v * base + digit END;
    INC(i)
  END;
  IF over THEN Fail(s, d, "number too large") ELSE s.intVal := v END
END SetValue;

(*@ purpose: Дописать к лексеме подряд идущие десятичные цифры; long только поднимается.
    modifies: s^, long
*)
PROCEDURE TakeDigits(s: Scanner; VAR long: BOOLEAN);
BEGIN
  (*@ invariant -: прочитанные цифры дописаны к лексеме
      variant: s.size - s.pos
  *)
  WHILE IsDigit(s.src[s.pos]) DO Take(s, long) END
END TakeDigits;

(*@ purpose: Прочитать вещественное число; целая часть уже в лексеме, текущий знак -- точка.
    pre 20: s.src[s.pos] = "."
    modifies: s^, long
*)
PROCEDURE TakeReal(s: Scanner; VAR long: BOOLEAN);
  VAR c: CHAR;
BEGIN
  ASSERT(s.src[s.pos] = ".", 20);
  Take(s, long);
  TakeDigits(s, long);
  c := s.src[s.pos];
  IF (c = "E") OR (c = "D") THEN
    Take(s, long);
    c := s.src[s.pos];
    IF (c = "+") OR (c = "-") THEN Take(s, long) END
  END
END TakeReal;

(*@ purpose: Прочитать число: целое, вещественное или код знака.
    pre 20: IsDigit(s.src[s.pos])
    modifies: s^, d^
*)
PROCEDURE ReadNumber(s: Scanner; d: Diag.List);
  VAR long, hex, expOk: BOOLEAN; c: CHAR;
BEGIN
  ASSERT(IsDigit(s.src[s.pos]), 20);
  long := FALSE; hex := FALSE; c := s.src[s.pos];
  (*@ invariant -: лексема -- прочитанные шестнадцатеричные цифры; hex -- среди них есть буква
      variant: s.size - s.pos
  *)
  WHILE IsDigit(c) OR (c >= "A") & (c <= "F") DO
    hex := hex OR ~IsDigit(c); Take(s, long); c := s.src[s.pos]
  END;
  IF (c = ".") & (Peek(s, 1) # ".") THEN
    s.kind := Real;
    TakeReal(s, long);
    c := s.lex[s.lexLen - 1];
    expOk := IsDigit(s.src[s.pos]) OR (c # "E") & (c # "D") & (c # "+") & (c # "-");
    TakeDigits(s, long);
    IF hex THEN Fail(s, d, "hexadecimal digit in real number")
    ELSIF ~expOk THEN Fail(s, d, "digit expected in exponent")
    END
  ELSIF (c = "H") OR (c = "X") THEN
    Take(s, long);
    IF c = "H" THEN s.kind := Int ELSE s.kind := Char END;
    IF ~long THEN SetValue(s, d, 16, s.lexLen - 1) END;
    IF (s.kind = Char) & (s.intVal > 255) THEN Fail(s, d, "character code too large") END
  ELSIF hex THEN
    Fail(s, d, "H or X expected after hexadecimal digits")
  ELSE
    s.kind := Int;
    IF ~long THEN SetValue(s, d, 10, s.lexLen) END
  END;
  IF long THEN Fail(s, d, "number too long") END
END ReadNumber;

(*@ purpose: Прочитать строку в кавычках; текст лексемы -- без кавычек.
    pre 20: (s.src[s.pos] = 22X) OR (s.src[s.pos] = "'")
    post -: строка с переводом строки читается до закрывающей кавычки и объявляется ошибочной
    modifies: s^, d^
*)
PROCEDURE ReadString(s: Scanner; d: Diag.List);
  VAR q, c: CHAR; long, nl: BOOLEAN;
BEGIN
  ASSERT((s.src[s.pos] = 22X) OR (s.src[s.pos] = "'"), 20);
  q := s.src[s.pos]; Advance(s);
  s.kind := String; long := FALSE; nl := FALSE; c := s.src[s.pos];
  (*@ invariant -: лексема -- прочитанная часть строки
      variant: s.size - s.pos
  *)
  WHILE (c # q) & (c # 0X) DO
    nl := nl OR (c = 0AX); Take(s, long); c := s.src[s.pos]
  END;
  IF c = 0X THEN Fail(s, d, "string not terminated") ELSE Advance(s) END;
  IF nl THEN Fail(s, d, "line break in string")
  ELSIF long THEN Fail(s, d, "string too long")
  END
END ReadString;

(*@ purpose: Прочитать комментарий после открывающей скобки (у аннотации -- и после @),
      учитывая вложенность; при collect его текст собирается в лексему.
    post -: closed -- комментарий закрыт, pos -- за ним; иначе pos = size
    modifies: s^, closed, long
*)
PROCEDURE ReadComment(s: Scanner; collect: BOOLEAN; VAR closed, long: BOOLEAN);
  VAR depth: INTEGER; c, n: CHAR;
BEGIN
  depth := 1; long := FALSE;
  (*@ invariant -: depth -- число незакрытых комментариев
      variant: s.size - s.pos
  *)
  WHILE (depth > 0) & (s.pos < s.size) DO
    c := s.src[s.pos]; n := Peek(s, 1);
    IF (c = "(") & (n = "*") OR (c = "*") & (n = ")") THEN
      IF c = "(" THEN INC(depth) ELSE DEC(depth) END;
      IF collect & (depth > 0) THEN Append(s, c, long); Append(s, n, long) END;
      Advance(s); Advance(s)
    ELSE
      IF collect THEN Append(s, c, long) END;
      Advance(s)
    END
  END;
  closed := depth = 0
END ReadComment;

(*@ purpose: Прочитать операцию или разделитель; иной знак -- ошибка.
    pre 20: s.pos < s.size
    modifies: s^, d^
*)
PROCEDURE ReadSymbol(s: Scanner; d: Diag.List);
  VAR c, n: CHAR; long: BOOLEAN;
BEGIN
  ASSERT(s.pos < s.size, 20);
  long := FALSE; c := s.src[s.pos]; n := Peek(s, 1);
  Take(s, long);
  CASE c OF
    "+": s.kind := Plus
  | "-": s.kind := Minus
  | "*": s.kind := Times
  | "/": s.kind := Slash
  | "~": s.kind := Tilde
  | "&": s.kind := And
  | ",": s.kind := Comma
  | ";": s.kind := Semicolon
  | "|": s.kind := Bar
  | "(": s.kind := LParen
  | ")": s.kind := RParen
  | "[": s.kind := LBrack
  | "]": s.kind := RBrack
  | "{": s.kind := LBrace
  | "}": s.kind := RBrace
  | "^": s.kind := Caret
  | "=": s.kind := Eql
  | "#": s.kind := Neq
  | ".": IF n = "." THEN Take(s, long); s.kind := Upto ELSE s.kind := Dot END
  | ":": IF n = "=" THEN Take(s, long); s.kind := Becomes ELSE s.kind := Colon END
  | "<": IF n = "=" THEN Take(s, long); s.kind := Leq ELSE s.kind := Lss END
  | ">": IF n = "=" THEN Take(s, long); s.kind := Geq ELSE s.kind := Gtr END
  ELSE
    Fail(s, d, "illegal character")
  END
END ReadSymbol;

(*@ purpose: Текущий знак начинает пробельный промежуток или комментарий (не аннотацию).
    modifies: -
*)
PROCEDURE AtBlank(s: Scanner): BOOLEAN;
  VAR c: CHAR;
BEGIN
  c := s.src[s.pos];
  RETURN (c # 0X) & (c <= " ") OR (c = "(") & (Peek(s, 1) = "*") & (Peek(s, 2) # "@")
END AtBlank;

(*@ purpose: Пропустить пробельные знаки и комментарии; о незакрытом комментарии
      сообщить в d.
    modifies: s^, d^
*)
PROCEDURE SkipBlanks(s: Scanner; d: Diag.List);
  VAR closed, long: BOOLEAN; line, col: INTEGER;
BEGIN
  (*@ invariant -: пропущенные знаки -- пробельные или комментарии
      variant: s.size - s.pos
  *)
  WHILE AtBlank(s) DO
    IF s.src[s.pos] <= " " THEN
      Advance(s)
    ELSE
      line := s.line; col := s.col;
      Advance(s); Advance(s);
      ReadComment(s, FALSE, closed, long);
      IF ~closed THEN Diag.Add(d, Diag.Error, line, col, "comment not terminated") END
    END
  END
END SkipBlanks;

(*@ purpose: Прочитать очередную лексему, начиная с pos.
    modifies: s^, d^
*)
PROCEDURE Read(s: Scanner; d: Diag.List);
  VAR c: CHAR; closed, long: BOOLEAN;
BEGIN
  SkipBlanks(s, d);
  s.offset := s.pos; s.tokLine := s.line; s.tokCol := s.col;
  s.kind := Eof; s.lexLen := 0; s.lex[0] := 0X; s.intVal := 0;
  c := s.src[s.pos];
  IF c = 0X THEN
    s.kind := Eof
  ELSIF IsLetter(c) THEN
    ReadIdent(s, d)
  ELSIF IsDigit(c) THEN
    ReadNumber(s, d)
  ELSIF (c = 22X) OR (c = "'") THEN
    ReadString(s, d)
  ELSIF (c = "(") & (Peek(s, 1) = "*") THEN
    Advance(s); Advance(s); Advance(s);
    s.kind := Annotation;
    ReadComment(s, TRUE, closed, long);
    IF ~closed THEN Fail(s, d, "annotation not terminated")
    ELSIF long THEN Fail(s, d, "annotation too long")
    END
  ELSE
    ReadSymbol(s, d)
  END
END Read;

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
  result := s.kind;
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
  result := s.tokLine;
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
  result := s.tokCol;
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
  result := s.size;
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
  result := s.offset;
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
  result := s.lexLen;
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
  COPY(s.lex, t);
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
  result := s.intVal;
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
  NEW(result);
  result.size := Strings.Length(src);
  NEW(result.src, result.size + 1);
  COPY(src, result.src^);
  result.pos := 0; result.line := 1; result.col := 1;
  Read(result, d);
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
  Read(s, d);
  ASSERT(Offset(s) > oldOffset, 60);
  ASSERT((Kind(s) # Illegal) OR (Diag.Errors(d) > oldErrors), 61);
  ASSERT(Valid(s), 100)
END Next;

END Scan.
