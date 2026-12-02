(*@ module: Diag
    kind: adt
    purpose: Накопление диагностик компилятора с позициями в исходном тексте.
    invariant 100: Valid
*)
MODULE Diag;

IMPORT Strings;

CONST
  MaxCount* = 100;  (* сколько записей хранится; остальные только учитываются в счётчиках *)
  MaxText* = 120;   (* размер буфера текста записи, включая завершающий 0X *)
  Error* = 0;       (* ошибка: программа не соответствует языку или правилам *)
  Warning* = 1;     (* предупреждение: сомнительное, но допустимое место *)

TYPE
  List* = POINTER TO ListDesc;
  Entry = RECORD
    sev, line, col: INTEGER;
    text: ARRAY MaxText OF CHAR       (* строка с 0X *)
  END;
  ListDesc = RECORD
    n: INTEGER;                       (* хранимые записи: items[0..n) *)
    total: INTEGER;                   (* добавлено всего, включая не сохранённые *)
    errors: INTEGER;                  (* из них с sev = Error *)
    items: ARRAY MaxCount OF Entry
  END;

(*@ purpose: Инвариант типа: счётчики согласованы, хранятся первые MaxCount записей.
    modifies: -
*)
PROCEDURE Valid(d: List): BOOLEAN;
BEGIN
  RETURN (d # NIL) & (d.n >= 0) & (d.n <= MaxCount) & (d.n <= d.total)
    & (d.errors >= 0) & (d.errors <= d.total)
    & ((d.n = d.total) OR (d.n = MaxCount))
END Valid;

(*@ purpose: Число хранимых записей.
    pre 20: d # NIL
    post 60: (result >= 0) & (result <= MaxCount)
    modifies: -
    example: Count(New()) = 0
*)
PROCEDURE Count*(d: List): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(d # NIL, 20);
  result := d.n;
  ASSERT((result >= 0) & (result <= MaxCount), 60);
  RETURN result
END Count;

(*@ purpose: Число добавленных записей, включая не сохранённые из-за переполнения.
    pre 20: d # NIL
    post 60: result >= Count(d)
    modifies: -
    example: после MaxCount + 5 вызовов Add на новом списке: Total(d) = MaxCount + 5
*)
PROCEDURE Total*(d: List): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(d # NIL, 20);
  result := d.total;
  ASSERT(result >= Count(d), 60);
  RETURN result
END Total;

(*@ purpose: Число добавленных записей с серьёзностью Error.
    pre 20: d # NIL
    post 60: (result >= 0) & (result <= Total(d))
    modifies: -
    example: после Add(d, Warning, ...) на новом списке: Errors(d) = 0
*)
PROCEDURE Errors*(d: List): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(d # NIL, 20);
  result := d.errors;
  ASSERT((result >= 0) & (result <= Total(d)), 60);
  RETURN result
END Errors;

(*@ purpose: Серьёзность записи номер i.
    pre 20: d # NIL
    pre 21: (i >= 0) & (i < Count(d))
    post 60: (result = Error) OR (result = Warning)
    modifies: -
    example: после Add(d, Warning, 1, 1, "w") на новом списке: Severity(d, 0) = Warning
*)
PROCEDURE Severity*(d: List; i: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(d # NIL, 20);
  ASSERT((i >= 0) & (i < Count(d)), 21);
  result := d.items[i].sev;
  ASSERT((result = Error) OR (result = Warning), 60);
  RETURN result
END Severity;

(*@ purpose: Строка исходного текста записи номер i (с 1).
    pre 20: d # NIL
    pre 21: (i >= 0) & (i < Count(d))
    post 60: result >= 1
    modifies: -
    example: после Add(d, Error, 3, 5, "x") на новом списке: Line(d, 0) = 3
*)
PROCEDURE Line*(d: List; i: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(d # NIL, 20);
  ASSERT((i >= 0) & (i < Count(d)), 21);
  result := d.items[i].line;
  ASSERT(result >= 1, 60);
  RETURN result
END Line;

(*@ purpose: Столбец исходного текста записи номер i (с 1, в байтах).
    pre 20: d # NIL
    pre 21: (i >= 0) & (i < Count(d))
    post 60: result >= 1
    modifies: -
    example: после Add(d, Error, 3, 5, "x") на новом списке: Col(d, 0) = 5
*)
PROCEDURE Col*(d: List; i: INTEGER): INTEGER;
  VAR result: INTEGER;
BEGIN
  ASSERT(d # NIL, 20);
  ASSERT((i >= 0) & (i < Count(d)), 21);
  result := d.items[i].col;
  ASSERT(result >= 1, 60);
  RETURN result
END Col;

(*@ purpose: Скопировать текст записи номер i в s.
    pre 20: d # NIL
    pre 21: (i >= 0) & (i < Count(d))
    pre 22: LEN(s) >= MaxText
    post 60: Strings.Length(s) < MaxText
    post -: s -- сохранённый текст записи, завершённый 0X
    modifies: s
    example: после Add(d, Error, 3, 5, "x") на новом списке: GetText(d, 0, s) даёт s = "x"
*)
PROCEDURE GetText*(d: List; i: INTEGER; VAR s: ARRAY OF CHAR);
BEGIN
  ASSERT(d # NIL, 20);
  ASSERT((i >= 0) & (i < Count(d)), 21);
  ASSERT(LEN(s) >= MaxText, 22);
  COPY(d.items[i].text, s);
  ASSERT(Strings.Length(s) < MaxText, 60)
END GetText;

(*@ purpose: Создать пустой список.
    post 60: result # NIL
    post 61: (Count(result) = 0) & (Total(result) = 0) & (Errors(result) = 0)
    modifies: -
    example: Total(New()) = 0
*)
PROCEDURE New*(): List;
  VAR result: List;
BEGIN
  NEW(result);
  result.n := 0; result.total := 0; result.errors := 0;
  ASSERT(result # NIL, 60);
  ASSERT((Count(result) = 0) & (Total(result) = 0) & (Errors(result) = 0), 61);
  ASSERT(Valid(result), 100);
  RETURN result
END New;

(*@ purpose: Добавить запись. Если хранилище заполнено, запись только учитывается в счётчиках.
    pre 20: d # NIL
    pre 21: (sev = Error) OR (sev = Warning)
    pre 22: line >= 1
    pre 23: col >= 1
    pre 24: Total(d) < MAX(INTEGER)
    old oldCount: Count(d)
    old oldTotal: Total(d)
    old oldErrors: Errors(d)
    post 60: Total(d) = oldTotal + 1
    post 61: (sev = Error) & (Errors(d) = oldErrors + 1)
      OR (sev = Warning) & (Errors(d) = oldErrors)
    post 62: (oldCount < MaxCount) & (Count(d) = oldCount + 1)
      OR (oldCount = MaxCount) & (Count(d) = MaxCount)
    post 63: (oldCount = MaxCount)
      OR (Severity(d, oldCount) = sev) & (Line(d, oldCount) = line) & (Col(d, oldCount) = col)
    post -: сохранённый текст -- начало text до первого 0X, не длиннее MaxText - 1 знаков
    modifies: d^
    example: Add(d, Error, 3, 5, "x") на новом d: Count(d) = 1, Errors(d) = 1, Line(d, 0) = 3
*)
PROCEDURE Add*(d: List; sev, line, col: INTEGER; text: ARRAY OF CHAR);
  VAR oldCount, oldTotal, oldErrors, j: INTEGER;
BEGIN
  ASSERT(d # NIL, 20);
  ASSERT((sev = Error) OR (sev = Warning), 21);
  ASSERT(line >= 1, 22);
  ASSERT(col >= 1, 23);
  ASSERT(Total(d) < MAX(INTEGER), 24);
  oldCount := Count(d);
  oldTotal := Total(d);
  oldErrors := Errors(d);
  IF d.n < MaxCount THEN
    d.items[d.n].sev := sev; d.items[d.n].line := line; d.items[d.n].col := col;
    j := 0;
    (*@ invariant -: text[0..j) скопирован в начало буфера записи
        variant: MaxText - 1 - j
    *)
    WHILE (j < LEN(text)) & (j < MaxText - 1) & (text[j] # 0X) DO
      d.items[d.n].text[j] := text[j]; INC(j)
    END;
    d.items[d.n].text[j] := 0X;
    INC(d.n)
  END;
  INC(d.total);
  IF sev = Error THEN INC(d.errors) END;
  ASSERT(Total(d) = oldTotal + 1, 60);
  ASSERT((sev = Error) & (Errors(d) = oldErrors + 1)
    OR (sev = Warning) & (Errors(d) = oldErrors), 61);
  ASSERT((oldCount < MaxCount) & (Count(d) = oldCount + 1)
    OR (oldCount = MaxCount) & (Count(d) = MaxCount), 62);
  ASSERT((oldCount = MaxCount)
    OR (Severity(d, oldCount) = sev) & (Line(d, oldCount) = line) & (Col(d, oldCount) = col), 63);
  ASSERT(Valid(d), 100)
END Add;

END Diag.
