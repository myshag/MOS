(*@ module: Annot
    kind: adt
    purpose: Разбор текста аннотации на клаузы: ключ, код или имя, текст.
    invariant 100: Valid
    note: Клауза начинается с новой строки (первая -- с начала текста) словом-ключом, затем
      необязательным кодом, чертой или именем и двоеточием. Остальные строки до следующей
      клаузы -- продолжение текста. Текст клаузы хранится с пробельными промежутками,
      сжатыми до одного пробела. Ошибки разбора добавляются в Diag.List.
*)
MODULE Annot;

IMPORT Diag, Strings;

CONST
  MaxClauses* = 64;   (* клауз в аннотации; остальные отбрасываются с ошибкой *)
  MaxName* = 32;      (* размер буфера имени клаузы old, включая 0X *)
  MaxCode* = 999999;  (* наибольший допустимый код *)

  (* значения Code, не являющиеся кодом *)
  NoCode* = -1;       (* у клаузы нет кода *)
  Dash* = -2;         (* вместо кода стоит черта *)

  (* виды клауз *)
  KModule* = 1; KKind* = 2; KPurpose* = 3; KInvariant* = 4; KPre* = 5; KPost* = 6;
  KOld* = 7; KModifies* = 8; KExample* = 9; KVariant* = 10; KNote* = 11;
  MaxKind* = 11;

TYPE
  Annotation* = POINTER TO AnnotDesc;
  Text = POINTER TO ARRAY OF CHAR;
  Clause = RECORD
    kind, code: INTEGER;
    line, col: INTEGER;                (* позиция ключевого слова *)
    textStart, textLen: INTEGER;       (* текст клаузы: buf[textStart..textStart+textLen) *)
    name: ARRAY MaxName OF CHAR        (* имя у клаузы old, иначе пустая строка *)
  END;
  AnnotDesc = RECORD
    n: INTEGER;                        (* клаузы items[0..n) *)
    buf: Text;                         (* сжатые тексты клауз подряд *)
    bufLen: INTEGER;                   (* занятая часть buf *)
    items: ARRAY MaxClauses OF Clause
  END;

(*@ purpose: Инвариант типа: счётчики в пределах, буфер на месте.
    modifies: -
*)
PROCEDURE Valid(a: Annotation): BOOLEAN;
BEGIN
  RETURN (a # NIL) & (a.buf # NIL) & (a.n >= 0) & (a.n <= MaxClauses)
    & (a.bufLen >= 0) & (a.bufLen <= LEN(a.buf^))
END Valid;

CONST
  (* вид знака после ключа в заголовке клаузы *)
  TokNone = 0; TokDash = 1; TokNumber = 2; TokName = 3;

TYPE
  Head = RECORD                        (* разобранный заголовок клаузы *)
    kind, tok, code: INTEGER;
    nameStart, nameLen: INTEGER;
    endPos: INTEGER                    (* индекс знака после двоеточия *)
  END;
  State = RECORD                       (* состояние разбора *)
    a: Annotation;
    d: Diag.List;
    open: BOOLEAN;                     (* есть клауза, к которой добавляется текст *)
    reported: BOOLEAN;                 (* уже сообщено о тексте вне клауз *)
    overflow: BOOLEAN                  (* уже сообщено о переполнении *)
  END;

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

(*@ purpose: Пробельный знак, кроме перевода строки и конца текста.
    modifies: -
*)
PROCEDURE IsBlank(c: CHAR): BOOLEAN;
BEGIN
  RETURN (c # 0AX) & (c # 0X) & (c <= " ")
END IsBlank;

(*@ purpose: Индекс первого непробельного знака начиная с p, но не дальше end.
    pre 20: (p >= 0) & (p <= end) & (end <= LEN(text))
    post 60: (result >= p) & (result <= end)
    modifies: -
*)
PROCEDURE SkipBlanks(text: ARRAY OF CHAR; p, end: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT((p >= 0) & (p <= end) & (end <= LEN(text)), 20);
  result := p;
  (*@ invariant -: text[p..result) состоит из пробельных знаков
      variant: end - result
  *)
  WHILE (result < end) & IsBlank(text[result]) DO INC(result) END;
  ASSERT((result >= p) & (result <= end), 60);
  RETURN result
END SkipBlanks;

(*@ purpose: Вид клаузы по слову-ключу; 0, если слово не ключ.
    post 60: (result >= 0) & (result <= MaxKind)
    modifies: -
*)
PROCEDURE KeyKind(w: ARRAY OF CHAR): INTEGER;
  VAR result: INTEGER;
BEGIN
  result := 0;
  IF w = "module" THEN result := KModule ELSIF w = "kind" THEN result := KKind
  ELSIF w = "purpose" THEN result := KPurpose ELSIF w = "invariant" THEN result := KInvariant
  ELSIF w = "pre" THEN result := KPre ELSIF w = "post" THEN result := KPost
  ELSIF w = "old" THEN result := KOld ELSIF w = "modifies" THEN result := KModifies
  ELSIF w = "example" THEN result := KExample ELSIF w = "variant" THEN result := KVariant
  ELSIF w = "note" THEN result := KNote
  END;
  ASSERT((result >= 0) & (result <= MaxKind), 60);
  RETURN result
END KeyKind;

(*@ purpose: Прочитать десятичное число с позиции q; значения выше MaxCode дают MaxCode + 1.
    pre 20: (q >= 0) & (q <= end) & (end <= LEN(text))
    post 60: (v >= 0) & (v <= MaxCode + 1)
    post 61: (q >= qOld) & (q <= end)
    old qOld: q
    modifies: q, v
*)
PROCEDURE ReadNumber(text: ARRAY OF CHAR; end: INTEGER; VAR q, v: INTEGER);
  VAR qOld: INTEGER;
BEGIN
  ASSERT((q >= 0) & (q <= end) & (end <= LEN(text)), 20);
  qOld := q; v := 0;
  (*@ invariant -: 0 <= v <= MaxCode + 1; v -- значение прочитанных цифр, обрезанное сверху
      variant: end - q
  *)
  WHILE (q < end) & IsDigit(text[q]) DO
    IF v <= MaxCode THEN v := v * 10 + (ORD(text[q]) - ORD("0")) END;
    IF v > MaxCode THEN v := MaxCode + 1 END;
    INC(q)
  END;
  ASSERT((v >= 0) & (v <= MaxCode + 1), 60);
  ASSERT((q >= qOld) & (q <= end), 61)
END ReadNumber;

(*@ purpose: Разобрать заголовок клаузы text[p..end): ключ, необязательный код, черта или имя
      и двоеточие. Ложь, если строка не начинается заголовком.
    pre 20: (p >= 0) & (p <= end) & (end <= LEN(text))
    post 60: result => (h.kind >= 1) & (h.kind <= MaxKind)
    post 61: result => (h.endPos > p) & (h.endPos <= end)
    post 62: result => (h.nameStart >= p) & (h.nameStart + h.nameLen <= end)
    modifies: h
*)
PROCEDURE MatchHead(text: ARRAY OF CHAR; p, end: INTEGER; VAR h: Head): BOOLEAN;
  VAR q, k: INTEGER; w: ARRAY 16 OF CHAR; result: BOOLEAN;
BEGIN
  ASSERT((p >= 0) & (p <= end) & (end <= LEN(text)), 20);
  h.kind := 0; h.tok := TokNone; h.code := NoCode;
  h.nameStart := p; h.nameLen := 0; h.endPos := p;
  q := p; k := 0;
  (*@ invariant -: w[0..k) -- начало слова из букв text[p..q)
      variant: end - q
  *)
  WHILE (q < end) & IsLetter(text[q]) DO
    IF k < LEN(w) - 1 THEN w[k] := text[q]; INC(k) END;
    INC(q)
  END;
  w[k] := 0X;
  h.kind := KeyKind(w);
  result := FALSE;
  IF h.kind > 0 THEN
    q := SkipBlanks(text, q, end);
    IF (q < end) & (text[q] = "-") THEN
      h.tok := TokDash; INC(q)
    ELSIF (q < end) & IsDigit(text[q]) THEN
      h.tok := TokNumber; ReadNumber(text, end, q, h.code)
    ELSIF (q < end) & IsLetter(text[q]) THEN
      h.tok := TokName; h.nameStart := q;
      (*@ invariant -: text[nameStart..q) -- буквы и цифры имени
          variant: end - q
      *)
      WHILE (q < end) & (IsLetter(text[q]) OR IsDigit(text[q])) DO INC(q) END;
      h.nameLen := q - h.nameStart
    END;
    q := SkipBlanks(text, q, end);
    IF (q < end) & (text[q] = ":") THEN h.endPos := q + 1; result := TRUE END
  END;
  ASSERT(~result OR (h.kind >= 1) & (h.kind <= MaxKind), 60);
  ASSERT(~result OR (h.endPos > p) & (h.endPos <= end), 61);
  ASSERT(~result OR (h.nameStart >= p) & (h.nameStart + h.nameLen <= end), 62);
  RETURN result
END MatchHead;

(*@ purpose: Добавить в текст последней клаузы слова text[from..to), разделяя слова одним пробелом.
    pre 20: st.a # NIL
    pre 21: st.open & (st.a.n > 0)
    pre 22: (from >= 0) & (from <= to) & (to <= LEN(text))
    modifies: st.a^
*)
PROCEDURE AppendText(VAR st: State; text: ARRAY OF CHAR; from, to: INTEGER);
  VAR i, k: INTEGER;
BEGIN
  ASSERT(st.a # NIL, 20);
  ASSERT(st.open & (st.a.n > 0), 21);
  ASSERT((from >= 0) & (from <= to) & (to <= LEN(text)), 22);
  k := st.a.n - 1; i := from;
  (*@ invariant -: bufLen растёт только на копируемые знаки и разделители
      variant: to - i
  *)
  WHILE i < to DO
    IF text[i] <= " " THEN
      INC(i)
    ELSE
      IF st.a.items[k].textLen > 0 THEN
        st.a.buf[st.a.bufLen] := " "; INC(st.a.bufLen); INC(st.a.items[k].textLen)
      END;
      (*@ invariant -: скопировано слово text[start..i)
          variant: to - i
      *)
      WHILE (i < to) & (text[i] > " ") DO
        st.a.buf[st.a.bufLen] := text[i]; INC(st.a.bufLen); INC(st.a.items[k].textLen);
        INC(i)
      END
    END
  END
END AppendText;

(*@ purpose: Закрыть открытую клаузу; пустой текст -- ошибка.
    modifies: st.d^, st
*)
PROCEDURE Finish(VAR st: State);
BEGIN
  IF st.open THEN
    ASSERT(st.a.n > 0, 20);
    IF st.a.items[st.a.n - 1].textLen = 0 THEN
      Diag.Add(st.d, Diag.Error, st.a.items[st.a.n - 1].line, st.a.items[st.a.n - 1].col,
        "clause text expected")
    END;
    st.open := FALSE
  END
END Finish;

(*@ purpose: Согласованность заголовка с видом клаузы; текст первой найденной ошибки.
    post 60: Strings.Length(msg) < LEN(msg)
    modifies: msg
*)
PROCEDURE HeadError(h: Head; VAR msg: ARRAY OF CHAR);
BEGIN
  msg[0] := 0X;
  IF (h.kind = KPre) OR (h.kind = KPost) OR (h.kind = KInvariant) THEN
    IF (h.tok # TokDash) & (h.tok # TokNumber) THEN COPY("code or - expected", msg)
    ELSIF (h.tok = TokNumber) & (h.code > MaxCode) THEN COPY("code too large", msg)
    END
  ELSIF h.kind = KOld THEN
    IF h.tok # TokName THEN COPY("name expected", msg)
    ELSIF h.nameLen >= MaxName THEN COPY("name too long", msg)
    END
  ELSIF h.tok # TokNone THEN
    COPY("unexpected code or name", msg)
  END
END HeadError;

(*@ purpose: Открыть новую клаузу по заголовку h в позиции (line, col) и проверить заголовок.
      При переполнении клауза не создаётся и о нём сообщается один раз.
    pre 20: st.a # NIL
    pre 21: (line >= 1) & (col >= 1)
    pre 22: (h.nameStart >= 0) & (h.nameStart + h.nameLen <= LEN(text))
    modifies: st
*)
PROCEDURE BeginClause(VAR st: State; text: ARRAY OF CHAR; h: Head; line, col: INTEGER);
  VAR i, j: INTEGER; msg: ARRAY 32 OF CHAR;
BEGIN
  ASSERT(st.a # NIL, 20);
  ASSERT((line >= 1) & (col >= 1), 21);
  ASSERT((h.nameStart >= 0) & (h.nameStart + h.nameLen <= LEN(text)), 22);
  IF st.a.n >= MaxClauses THEN
    IF ~st.overflow THEN
      Diag.Add(st.d, Diag.Error, line, col, "too many clauses");
      st.overflow := TRUE
    END;
    st.open := FALSE
  ELSE
    i := st.a.n;
    st.a.items[i].kind := h.kind; st.a.items[i].code := NoCode;
    st.a.items[i].line := line; st.a.items[i].col := col;
    st.a.items[i].textStart := st.a.bufLen; st.a.items[i].textLen := 0;
    st.a.items[i].name[0] := 0X;
    HeadError(h, msg);
    IF msg[0] # 0X THEN
      Diag.Add(st.d, Diag.Error, line, col, msg)
    ELSIF h.tok = TokDash THEN
      st.a.items[i].code := Dash
    ELSIF h.tok = TokNumber THEN
      st.a.items[i].code := h.code
    ELSIF h.tok = TokName THEN
      FOR j := 0 TO h.nameLen - 1 DO st.a.items[i].name[j] := text[h.nameStart + j] END;
      st.a.items[i].name[h.nameLen] := 0X
    END;
    INC(st.a.n);
    st.open := TRUE
  END
END BeginClause;

(*@ purpose: Обработать строку text[lineStart..lineEnd): заголовок клаузы, продолжение или текст
      вне клауз (ошибка, один раз). col0 -- столбец знака text[lineStart].
    pre 20: st.a # NIL
    pre 21: (lineStart >= 0) & (lineStart <= lineEnd) & (lineEnd <= LEN(text))
    pre 22: (lineNo >= 1) & (col0 >= 1)
    pre 23: col0 < MAX(INTEGER) - LEN(text)
    modifies: st
*)
PROCEDURE ProcessLine(VAR st: State; text: ARRAY OF CHAR;
  lineStart, lineEnd, lineNo, col0: INTEGER);
  VAR p: INTEGER; h: Head;
BEGIN
  ASSERT(st.a # NIL, 20);
  ASSERT((lineStart >= 0) & (lineStart <= lineEnd) & (lineEnd <= LEN(text)), 21);
  ASSERT((lineNo >= 1) & (col0 >= 1), 22);
  ASSERT(col0 < MAX(INTEGER) - LEN(text), 23);
  p := SkipBlanks(text, lineStart, lineEnd);
  IF p < lineEnd THEN
    IF MatchHead(text, p, lineEnd, h) THEN
      Finish(st);
      BeginClause(st, text, h, lineNo, col0 + (p - lineStart));
      IF st.open THEN AppendText(st, text, h.endPos, lineEnd) END
    ELSIF st.open THEN
      AppendText(st, text, p, lineEnd)
    ELSIF (st.a.n = 0) & ~st.reported THEN
      Diag.Add(st.d, Diag.Error, lineNo, col0 + (p - lineStart), "clause expected");
      st.reported := TRUE
    END
  END
END ProcessLine;

(*@ purpose: Число клауз.
    pre 20: a # NIL
    post 60: (result >= 0) & (result <= MaxClauses)
    modifies: -
    example: для текста " kind: adt" Count = 1
*)
PROCEDURE Count*(a: Annotation): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(a # NIL, 20);
  result := a.n;
  ASSERT((result >= 0) & (result <= MaxClauses), 60);
  RETURN result
END Count;

(*@ purpose: Вид клаузы номер i.
    pre 20: a # NIL
    pre 21: (i >= 0) & (i < Count(a))
    post 60: (result >= 1) & (result <= MaxKind)
    modifies: -
    example: для текста " kind: adt": Kind(a, 0) = KKind
*)
PROCEDURE Kind*(a: Annotation; i: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(a # NIL, 20);
  ASSERT((i >= 0) & (i < Count(a)), 21);
  result := a.items[i].kind;
  ASSERT((result >= 1) & (result <= MaxKind), 60);
  RETURN result
END Kind;

(*@ purpose: Код клаузы номер i: число, Dash или NoCode.
    pre 20: a # NIL
    pre 21: (i >= 0) & (i < Count(a))
    post 60: (result >= Dash) & (result <= MaxCode)
    modifies: -
    example: для текста " pre 20: x": Code(a, 0) = 20
*)
PROCEDURE Code*(a: Annotation; i: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(a # NIL, 20);
  ASSERT((i >= 0) & (i < Count(a)), 21);
  result := a.items[i].code;
  ASSERT((result >= Dash) & (result <= MaxCode), 60);
  RETURN result
END Code;

(*@ purpose: Строка ключевого слова клаузы номер i.
    pre 20: a # NIL
    pre 21: (i >= 0) & (i < Count(a))
    post 60: result >= 1
    modifies: -
    example: для text " kind: a" и line = 10: Line(a, 0) = 10
*)
PROCEDURE Line*(a: Annotation; i: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(a # NIL, 20);
  ASSERT((i >= 0) & (i < Count(a)), 21);
  result := a.items[i].line;
  ASSERT(result >= 1, 60);
  RETURN result
END Line;

(*@ purpose: Столбец ключевого слова клаузы номер i.
    pre 20: a # NIL
    pre 21: (i >= 0) & (i < Count(a))
    post 60: result >= 1
    modifies: -
    example: для text " kind: a" и col = 7: Col(a, 0) = 8
*)
PROCEDURE Col*(a: Annotation; i: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(a # NIL, 20);
  ASSERT((i >= 0) & (i < Count(a)), 21);
  result := a.items[i].col;
  ASSERT(result >= 1, 60);
  RETURN result
END Col;

(*@ purpose: Длина текста клаузы номер i.
    pre 20: a # NIL
    pre 21: (i >= 0) & (i < Count(a))
    post 60: result >= 0
    modifies: -
    example: для текста " purpose: a  b": TextLength(a, 0) = 3
*)
PROCEDURE TextLength*(a: Annotation; i: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(a # NIL, 20);
  ASSERT((i >= 0) & (i < Count(a)), 21);
  result := a.items[i].textLen;
  ASSERT(result >= 0, 60);
  RETURN result
END TextLength;

(*@ purpose: Скопировать текст клаузы номер i в s.
    pre 20: a # NIL
    pre 21: (i >= 0) & (i < Count(a))
    pre 22: LEN(s) > TextLength(a, i)
    post 60: Strings.Length(s) = TextLength(a, i)
    post -: s -- текст клаузы без ключа, кода и двоеточия, пробельные промежутки сжаты
    modifies: s
    example: для текста " pre 20: a  >=   0": s = "a >= 0"
*)
PROCEDURE GetText*(a: Annotation; i: INTEGER; VAR s: ARRAY OF CHAR);
  VAR j: INTEGER;
BEGIN
  ASSERT(a # NIL, 20);
  ASSERT((i >= 0) & (i < Count(a)), 21);
  ASSERT(LEN(s) > TextLength(a, i), 22);
  j := 0;
  (*@ invariant -: s[0..j) -- первые j знаков текста клаузы
      variant: a.items[i].textLen - j
  *)
  WHILE j < a.items[i].textLen DO
    s[j] := a.buf[a.items[i].textStart + j]; INC(j)
  END;
  s[j] := 0X;
  ASSERT(Strings.Length(s) = TextLength(a, i), 60)
END GetText;

(*@ purpose: Скопировать имя клаузы old номер i в s; у остальных клауз -- пустая строка.
    pre 20: a # NIL
    pre 21: (i >= 0) & (i < Count(a))
    pre 22: LEN(s) >= MaxName
    post 60: Strings.Length(s) < MaxName
    post 61: (Kind(a, i) = KOld) OR (Strings.Length(s) = 0)
    modifies: s
    example: для текста " old oldSize: Size(s)": s = "oldSize"
*)
PROCEDURE GetName*(a: Annotation; i: INTEGER; VAR s: ARRAY OF CHAR);
BEGIN
  ASSERT(a # NIL, 20);
  ASSERT((i >= 0) & (i < Count(a)), 21);
  ASSERT(LEN(s) >= MaxName, 22);
  COPY(a.items[i].name, s);
  ASSERT(Strings.Length(s) < MaxName, 60);
  ASSERT((Kind(a, i) = KOld) OR (Strings.Length(s) = 0), 61)
END GetName;

(*@ purpose: Номер первой клаузы вида kind, начиная с from; -1, если такой нет.
    pre 20: a # NIL
    pre 21: (kind >= 1) & (kind <= MaxKind)
    pre 22: from >= 0
    post 60: (result = -1) OR (result >= from) & (result < Count(a))
    post 61: (result = -1) OR (Kind(a, result) = kind)
    modifies: -
    example: для текста " kind: a`pre 20: x": Find(a, KPre, 0) = 1
*)
PROCEDURE Find*(a: Annotation; kind, from: INTEGER): INTEGER;
  VAR result, j: INTEGER;
BEGIN
  ASSERT(a # NIL, 20);
  ASSERT((kind >= 1) & (kind <= MaxKind), 21);
  ASSERT(from >= 0, 22);
  result := -1; j := from;
  (*@ invariant -: среди клауз [from..j) нет вида kind, если result = -1
      variant: a.n - j
  *)
  WHILE (result = -1) & (j < a.n) DO
    IF a.items[j].kind = kind THEN result := j END;
    INC(j)
  END;
  ASSERT((result = -1) OR (result >= from) & (result < Count(a)), 60);
  ASSERT((result = -1) OR (Kind(a, result) = kind), 61);
  RETURN result
END Find;

(*@ purpose: Разобрать текст аннотации. line и col -- позиция первого знака text в файле.
    pre 20: d # NIL
    pre 21: Strings.Length(text) < LEN(text)
    pre 22: line >= 1
    pre 23: col >= 1
    pre 24: line < MAX(INTEGER) - Strings.Length(text)
    pre 25: col < MAX(INTEGER) - Strings.Length(text)
    pre 26: Diag.Total(d) < MAX(INTEGER) - Strings.Length(text)
    old oldErrors: Diag.Errors(d)
    post 60: result # NIL
    post 61: Count(result) <= MaxClauses
    post 62: (Count(result) > 0) OR (Diag.Errors(d) > oldErrors)
    post -: клаузы идут в порядке текста; о каждой синтаксической ошибке в d добавлена запись
    modifies: d^
    example: Parse(" kind: adt", 1, 1, d): Count = 1, Kind(0) = KKind, текст "adt"
    example: Parse("", 1, 1, d): Count = 0, Diag.Errors(d) = 1
*)
PROCEDURE Parse*(text: ARRAY OF CHAR; line, col: INTEGER; d: Diag.List): Annotation;
  VAR result: Annotation; oldErrors, n, lineStart, lineEnd, lineNo, col0: INTEGER; st: State;
BEGIN
  ASSERT(d # NIL, 20);
  ASSERT(Strings.Length(text) < LEN(text), 21);
  ASSERT(line >= 1, 22);
  ASSERT(col >= 1, 23);
  ASSERT(line < MAX(INTEGER) - Strings.Length(text), 24);
  ASSERT(col < MAX(INTEGER) - Strings.Length(text), 25);
  ASSERT(Diag.Total(d) < MAX(INTEGER) - Strings.Length(text), 26);
  oldErrors := Diag.Errors(d);
  n := Strings.Length(text);
  NEW(result);
  result.n := 0; result.bufLen := 0; NEW(result.buf, n + 1);
  st.a := result; st.d := d;
  st.open := FALSE; st.reported := FALSE; st.overflow := FALSE;
  lineStart := 0; lineNo := line;
  (*@ invariant -: строки text[0..lineStart) обработаны
      variant: n + 1 - lineStart
  *)
  WHILE lineStart <= n DO
    lineEnd := lineStart;
    WHILE (lineEnd < n) & (text[lineEnd] # 0AX) DO INC(lineEnd) END;
    IF lineNo = line THEN col0 := col ELSE col0 := 1 END;
    ProcessLine(st, text, lineStart, lineEnd, lineNo, col0);
    lineStart := lineEnd + 1; INC(lineNo)
  END;
  Finish(st);
  IF (result.n = 0) & ~st.reported THEN
    Diag.Add(d, Diag.Error, line, col, "empty annotation")
  END;
  ASSERT(result # NIL, 60);
  ASSERT(Count(result) <= MaxClauses, 61);
  ASSERT((Count(result) > 0) OR (Diag.Errors(d) > oldErrors), 62);
  ASSERT(Valid(result), 100);
  RETURN result
END Parse;

END Annot.
