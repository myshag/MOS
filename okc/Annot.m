(*@ module: Annot
    kind: adt
    purpose: Разбор текста аннотации на клаузы: ключ, код или имя, текст.
    invariant 100: Valid
    note: Клауза начинается с новой строки (первая -- с начала текста) словом-ключом, затем
      необязательным кодом, чертой или именем и двоеточием. Остальные строки до следующей
      клаузы -- продолжение текста. Текст клаузы хранится с пробельными промежутками,
      сжатыми до одного пробела. Ошибки разбора добавляются в Diag.List.
*)
module Annot;

import Diag, Strings;

const
  MaxClauses* = 64;   (* клауз в аннотации; остальные отбрасываются с ошибкой *)
  MaxName* = 32;      (* размер буфера имени клаузы old, включая 0X *)
  MaxCode* = 999999;  (* наибольший допустимый код *)

  (* значения Code, не являющиеся кодом *)
  NoCode* = -1;       (* у клаузы нет кода *)
  Dash* = -2;         (* вместо кода стоит черта *)

  (* виды клауз *)
  KModule* = 1; KKind* = 2; KPurpose* = 3; KInvariant* = 4; KPre* = 5; KPost* = 6;
  KOld* = 7; KModifies* = 8; KExample* = 9; KVariant* = 10; KNote* = 11; KSymbol* = 12;
  KInterrupt* = 13; KPath* = 14;
  MaxKind* = 14;
  (* вид знака после ключа в заголовке клаузы *)
  TokNone = 0; TokDash = 1; TokNumber = 2; TokName = 3;

type
  Annotation* = pointer to AnnotDesc;
  Text = pointer to array of char;
  Clause = record
    kind, code: integer;
    line, col: integer;                (* позиция ключевого слова *)
    textStart, textLen: integer;       (* текст клаузы: buf[textStart..textStart+textLen) *)
    name: array MaxName of char        (* имя у клаузы old, иначе пустая строка *)
  end;
  AnnotDesc = record
    n: integer;                        (* клаузы items[0..n) *)
    buf: Text;                         (* сжатые тексты клауз подряд *)
    bufLen: integer;                   (* занятая часть buf *)
    items: array MaxClauses of Clause
  end;
  Head = record                        (* разобранный заголовок клаузы *)
    kind, tok, code: integer;
    nameStart, nameLen: integer;
    endPos: integer                    (* индекс знака после двоеточия *)
  end;
  State = record                       (* состояние разбора *)
    a: Annotation;
    d: Diag.List;
    open: boolean;                     (* есть клауза, к которой добавляется текст *)
    reported: boolean;                 (* уже сообщено о тексте вне клауз *)
    overflow: boolean                  (* уже сообщено о переполнении *)
  end;

(*@ purpose: Инвариант типа: счётчики в пределах, буфер на месте.
    modifies: -
*)
procedure Valid(a: Annotation): boolean;
begin
  return (a # nil) & (a.buf # nil) & (a.n >= 0) & (a.n <= MaxClauses)
    & (a.bufLen >= 0) & (a.bufLen <= len(a.buf^))
end Valid;

(*@ purpose: Латинская буква.
    modifies: -
*)
procedure IsLetter(c: char): boolean;
begin
  return (c >= "A") & (c <= "Z") or (c >= "a") & (c <= "z")
end IsLetter;

(*@ purpose: Десятичная цифра.
    modifies: -
*)
procedure IsDigit(c: char): boolean;
begin
  return (c >= "0") & (c <= "9")
end IsDigit;

(*@ purpose: Пробельный знак, кроме перевода строки и конца текста.
    modifies: -
*)
procedure IsBlank(c: char): boolean;
begin
  return (c # 0AX) & (c # 0X) & (c <= " ")
end IsBlank;

(*@ purpose: Индекс первого непробельного знака начиная с p, но не дальше limit.
    pre 20: (p >= 0) & (p <= limit) & (limit <= len(text))
    post 60: (result >= p) & (result <= limit)
    modifies: -
*)
procedure SkipBlanks(text: array of char; p, limit: integer): integer;
  var result: integer;
begin
  assert((p >= 0) & (p <= limit) & (limit <= len(text)), 20);
  result := p;
  (*@ invariant -: text[p..result) состоит из пробельных знаков
      variant: limit - result
  *)
  while (result < limit) & IsBlank(text[result]) do inc(result) end;
  assert((result >= p) & (result <= limit), 60);
  return result
end SkipBlanks;

(*@ purpose: Вид клаузы по слову-ключу; 0, если слово не ключ.
    post 60: (result >= 0) & (result <= MaxKind)
    modifies: -
*)
procedure KeyKind(w: array of char): integer;
  var result: integer;
begin
  result := 0;
  if w = "module" then result := KModule elsif w = "kind" then result := KKind
  elsif w = "purpose" then result := KPurpose elsif w = "invariant" then result := KInvariant
  elsif w = "pre" then result := KPre elsif w = "post" then result := KPost
  elsif w = "old" then result := KOld elsif w = "modifies" then result := KModifies
  elsif w = "example" then result := KExample elsif w = "variant" then result := KVariant
  elsif w = "note" then result := KNote elsif w = "symbol" then result := KSymbol
  elsif w = "interrupt" then result := KInterrupt elsif w = "path" then result := KPath
  end;
  assert((result >= 0) & (result <= MaxKind), 60);
  return result
end KeyKind;

(*@ purpose: Прочитать десятичное число с позиции q; значения выше MaxCode дают MaxCode + 1.
    pre 20: (q >= 0) & (q <= limit) & (limit <= len(text))
    post 60: (v >= 0) & (v <= MaxCode + 1)
    post 61: (q >= qOld) & (q <= limit)
    old qOld: q
    modifies: q, v
*)
procedure ReadNumber(text: array of char; limit: integer; var q, v: integer);
  var qOld: integer;
begin
  assert((q >= 0) & (q <= limit) & (limit <= len(text)), 20);
  qOld := q; v := 0;
  (*@ invariant -: 0 <= v <= MaxCode + 1; v -- значение прочитанных цифр, обрезанное сверху
      variant: limit - q
  *)
  while (q < limit) & IsDigit(text[q]) do
    if v <= MaxCode then v := v * 10 + (ord(text[q]) - ord("0")) end;
    if v > MaxCode then v := MaxCode + 1 end;
    inc(q)
  end;
  assert((v >= 0) & (v <= MaxCode + 1), 60);
  assert((q >= qOld) & (q <= limit), 61)
end ReadNumber;

(*@ purpose: Разобрать заголовок клаузы text[p..limit): ключ, необязательный код, черта или имя
      и двоеточие. Ложь, если строка не начинается заголовком.
    pre 20: (p >= 0) & (p <= limit) & (limit <= len(text))
    post 60: ~result or (h.kind >= 1) & (h.kind <= MaxKind)
    post 61: ~result or (h.endPos > p) & (h.endPos <= limit)
    post 62: ~result or (h.nameStart >= p) & (h.nameStart + h.nameLen <= limit)
    modifies: h
*)
procedure MatchHead(text: array of char; p, limit: integer; var h: Head): boolean;
  var q, k: integer; w: array 16 of char; result: boolean;
begin
  assert((p >= 0) & (p <= limit) & (limit <= len(text)), 20);
  h.kind := 0; h.tok := TokNone; h.code := NoCode;
  h.nameStart := p; h.nameLen := 0; h.endPos := p;
  q := p; k := 0;
  (*@ invariant -: w[0..k) -- начало слова из букв text[p..q)
      variant: limit - q
  *)
  while (q < limit) & IsLetter(text[q]) do
    if k < len(w) - 1 then w[k] := text[q]; inc(k) end;
    inc(q)
  end;
  w[k] := 0X;
  h.kind := KeyKind(w);
  result := false;
  if h.kind > 0 then
    q := SkipBlanks(text, q, limit);
    if (q < limit) & (text[q] = "-") then
      h.tok := TokDash; inc(q)
    elsif (q < limit) & IsDigit(text[q]) then
      h.tok := TokNumber; ReadNumber(text, limit, q, h.code)
    elsif (q < limit) & IsLetter(text[q]) then
      h.tok := TokName; h.nameStart := q;
      (*@ invariant -: text[nameStart..q) -- буквы и цифры имени
          variant: limit - q
      *)
      while (q < limit) & (IsLetter(text[q]) or IsDigit(text[q])) do inc(q) end;
      h.nameLen := q - h.nameStart
    end;
    q := SkipBlanks(text, q, limit);
    if (q < limit) & (text[q] = ":") then h.endPos := q + 1; result := true end
  end;
  assert(~result or (h.kind >= 1) & (h.kind <= MaxKind), 60);
  assert(~result or (h.endPos > p) & (h.endPos <= limit), 61);
  assert(~result or (h.nameStart >= p) & (h.nameStart + h.nameLen <= limit), 62);
  return result
end MatchHead;

(*@ purpose: Добавить в текст последней клаузы слова text[from..upTo), разделяя их пробелом.
    pre 20: st.a # nil
    pre 21: st.open & (st.a.n > 0)
    pre 22: (from >= 0) & (from <= upTo) & (upTo <= len(text))
    modifies: st.a^
*)
procedure AppendText(var st: State; text: array of char; from, upTo: integer);
  var i, k: integer;
begin
  assert(st.a # nil, 20);
  assert(st.open & (st.a.n > 0), 21);
  assert((from >= 0) & (from <= upTo) & (upTo <= len(text)), 22);
  k := st.a.n - 1; i := from;
  (*@ invariant -: bufLen растёт только на копируемые знаки и разделители
      variant: upTo - i
  *)
  while i < upTo do
    if text[i] <= " " then
      inc(i)
    else
      if st.a.items[k].textLen > 0 then
        st.a.buf[st.a.bufLen] := " "; inc(st.a.bufLen); inc(st.a.items[k].textLen)
      end;
      (*@ invariant -: скопировано слово text[start..i)
          variant: upTo - i
      *)
      while (i < upTo) & (text[i] > " ") do
        st.a.buf[st.a.bufLen] := text[i]; inc(st.a.bufLen); inc(st.a.items[k].textLen);
        inc(i)
      end
    end
  end
end AppendText;

(*@ purpose: Закрыть открытую клаузу; пустой текст -- ошибка.
    modifies: st.d^, st
*)
procedure Finish(var st: State);
begin
  if st.open then
    assert(st.a.n > 0, 110);
    if st.a.items[st.a.n - 1].textLen = 0 then
      Diag.Add(st.d, Diag.Error, st.a.items[st.a.n - 1].line, st.a.items[st.a.n - 1].col,
        "clause text expected")
    end;
    st.open := false
  end
end Finish;

(*@ purpose: Согласованность заголовка с видом клаузы; текст первой найденной ошибки.
    post 60: Strings.Length(msg) < len(msg)
    modifies: msg
*)
procedure HeadError(h: Head; var msg: array of char);
begin
  msg[0] := 0X;
  if (h.kind = KPre) or (h.kind = KPost) or (h.kind = KInvariant) then
    if (h.tok # TokDash) & (h.tok # TokNumber) then copy("code or - expected", msg)
    elsif (h.tok = TokNumber) & (h.code > MaxCode) then copy("code too large", msg)
    end
  elsif h.kind = KOld then
    if h.tok # TokName then copy("name expected", msg)
    elsif h.nameLen >= MaxName then copy("name too long", msg)
    end
  elsif h.tok # TokNone then
    copy("unexpected code or name", msg)
  end;
  assert(Strings.Length(msg) < len(msg), 60)
end HeadError;

(*@ purpose: Открыть новую клаузу по заголовку h в позиции (line, col) и проверить заголовок.
      При переполнении клауза не создаётся и о нём сообщается один раз.
    pre 20: st.a # nil
    pre 21: (line >= 1) & (col >= 1)
    pre 22: (h.nameStart >= 0) & (h.nameStart + h.nameLen <= len(text))
    modifies: st
*)
procedure BeginClause(var st: State; text: array of char; h: Head; line, col: integer);
  var i, j: integer; msg: array 32 of char;
begin
  assert(st.a # nil, 20);
  assert((line >= 1) & (col >= 1), 21);
  assert((h.nameStart >= 0) & (h.nameStart + h.nameLen <= len(text)), 22);
  if st.a.n >= MaxClauses then
    if ~st.overflow then
      Diag.Add(st.d, Diag.Error, line, col, "too many clauses");
      st.overflow := true
    end;
    st.open := false
  else
    i := st.a.n;
    st.a.items[i].kind := h.kind; st.a.items[i].code := NoCode;
    st.a.items[i].line := line; st.a.items[i].col := col;
    st.a.items[i].textStart := st.a.bufLen; st.a.items[i].textLen := 0;
    st.a.items[i].name[0] := 0X;
    HeadError(h, msg);
    if msg[0] # 0X then
      Diag.Add(st.d, Diag.Error, line, col, msg)
    elsif h.tok = TokDash then
      st.a.items[i].code := Dash
    elsif h.tok = TokNumber then
      st.a.items[i].code := h.code
    elsif h.tok = TokName then
      for j := 0 to h.nameLen - 1 do st.a.items[i].name[j] := text[h.nameStart + j] end;
      st.a.items[i].name[h.nameLen] := 0X
    end;
    inc(st.a.n);
    st.open := true
  end
end BeginClause;

(*@ purpose: Обработать строку text[lineStart..lineEnd): заголовок клаузы, продолжение или текст
      вне клауз (ошибка, один раз). col0 -- столбец знака text[lineStart].
    pre 20: st.a # nil
    pre 21: (lineStart >= 0) & (lineStart <= lineEnd) & (lineEnd <= len(text))
    pre 22: (lineNo >= 1) & (col0 >= 1)
    pre 23: col0 < max(integer) - len(text)
    modifies: st
*)
procedure ProcessLine(var st: State; text: array of char;
  lineStart, lineEnd, lineNo, col0: integer);
  var p: integer; h: Head;
begin
  assert(st.a # nil, 20);
  assert((lineStart >= 0) & (lineStart <= lineEnd) & (lineEnd <= len(text)), 21);
  assert((lineNo >= 1) & (col0 >= 1), 22);
  assert(col0 < max(integer) - len(text), 23);
  p := SkipBlanks(text, lineStart, lineEnd);
  if p < lineEnd then
    if MatchHead(text, p, lineEnd, h) then
      Finish(st);
      BeginClause(st, text, h, lineNo, col0 + (p - lineStart));
      if st.open then AppendText(st, text, h.endPos, lineEnd) end
    elsif st.open then
      AppendText(st, text, p, lineEnd)
    elsif (st.a.n = 0) & ~st.reported then
      Diag.Add(st.d, Diag.Error, lineNo, col0 + (p - lineStart), "clause expected");
      st.reported := true
    end
  end
end ProcessLine;

(*@ purpose: Число клауз.
    pre 20: a # nil
    post 60: (result >= 0) & (result <= MaxClauses)
    modifies: -
    example: для текста " kind: adt" Count = 1
*)
procedure Count*(a: Annotation): integer;
  var result: integer;
begin
  assert(a # nil, 20);
  result := a.n;
  assert((result >= 0) & (result <= MaxClauses), 60);
  return result
end Count;

(*@ purpose: Вид клаузы номер i.
    pre 20: a # nil
    pre 21: (i >= 0) & (i < Count(a))
    post 60: (result >= 1) & (result <= MaxKind)
    modifies: -
    example: для текста " kind: adt": Kind(a, 0) = KKind
*)
procedure Kind*(a: Annotation; i: integer): integer;
  var result: integer;
begin
  assert(a # nil, 20);
  assert((i >= 0) & (i < Count(a)), 21);
  result := a.items[i].kind;
  assert((result >= 1) & (result <= MaxKind), 60);
  return result
end Kind;

(*@ purpose: Код клаузы номер i: число, Dash или NoCode.
    pre 20: a # nil
    pre 21: (i >= 0) & (i < Count(a))
    post 60: (result >= Dash) & (result <= MaxCode)
    modifies: -
    example: для текста " pre 20: x": Code(a, 0) = 20
*)
procedure Code*(a: Annotation; i: integer): integer;
  var result: integer;
begin
  assert(a # nil, 20);
  assert((i >= 0) & (i < Count(a)), 21);
  result := a.items[i].code;
  assert((result >= Dash) & (result <= MaxCode), 60);
  return result
end Code;

(*@ purpose: Строка ключевого слова клаузы номер i.
    pre 20: a # nil
    pre 21: (i >= 0) & (i < Count(a))
    post 60: result >= 1
    modifies: -
    example: для text " kind: a" и line = 10: Line(a, 0) = 10
*)
procedure Line*(a: Annotation; i: integer): integer;
  var result: integer;
begin
  assert(a # nil, 20);
  assert((i >= 0) & (i < Count(a)), 21);
  result := a.items[i].line;
  assert(result >= 1, 60);
  return result
end Line;

(*@ purpose: Столбец ключевого слова клаузы номер i.
    pre 20: a # nil
    pre 21: (i >= 0) & (i < Count(a))
    post 60: result >= 1
    modifies: -
    example: для text " kind: a" и col = 7: Col(a, 0) = 8
*)
procedure Col*(a: Annotation; i: integer): integer;
  var result: integer;
begin
  assert(a # nil, 20);
  assert((i >= 0) & (i < Count(a)), 21);
  result := a.items[i].col;
  assert(result >= 1, 60);
  return result
end Col;

(*@ purpose: Длина текста клаузы номер i.
    pre 20: a # nil
    pre 21: (i >= 0) & (i < Count(a))
    post 60: result >= 0
    modifies: -
    example: для текста " purpose: a  b": TextLength(a, 0) = 3
*)
procedure TextLength*(a: Annotation; i: integer): integer;
  var result: integer;
begin
  assert(a # nil, 20);
  assert((i >= 0) & (i < Count(a)), 21);
  result := a.items[i].textLen;
  assert(result >= 0, 60);
  return result
end TextLength;

(*@ purpose: Скопировать текст клаузы номер i в s.
    pre 20: a # nil
    pre 21: (i >= 0) & (i < Count(a))
    pre 22: len(s) > TextLength(a, i)
    post 60: Strings.Length(s) = TextLength(a, i)
    post -: s -- текст клаузы без ключа, кода и двоеточия, пробельные промежутки сжаты
    modifies: s
    example: для текста " pre 20: a  >=   0": s = "a >= 0"
*)
procedure GetText*(a: Annotation; i: integer; var s: array of char);
  var j: integer;
begin
  assert(a # nil, 20);
  assert((i >= 0) & (i < Count(a)), 21);
  assert(len(s) > TextLength(a, i), 22);
  j := 0;
  (*@ invariant -: s[0..j) -- первые j знаков текста клаузы
      variant: a.items[i].textLen - j
  *)
  while j < a.items[i].textLen do
    s[j] := a.buf[a.items[i].textStart + j]; inc(j)
  end;
  s[j] := 0X;
  assert(Strings.Length(s) = TextLength(a, i), 60)
end GetText;

(*@ purpose: Скопировать имя клаузы old номер i в s; у остальных клауз -- пустая строка.
    pre 20: a # nil
    pre 21: (i >= 0) & (i < Count(a))
    pre 22: len(s) >= MaxName
    post 60: Strings.Length(s) < MaxName
    post 61: (Kind(a, i) = KOld) or (Strings.Length(s) = 0)
    modifies: s
    example: для текста " old oldSize: Size(s)": s = "oldSize"
*)
procedure GetName*(a: Annotation; i: integer; var s: array of char);
begin
  assert(a # nil, 20);
  assert((i >= 0) & (i < Count(a)), 21);
  assert(len(s) >= MaxName, 22);
  copy(a.items[i].name, s);
  assert(Strings.Length(s) < MaxName, 60);
  assert((Kind(a, i) = KOld) or (Strings.Length(s) = 0), 61)
end GetName;

(*@ purpose: Номер первой клаузы вида kind, начиная с from; -1, если такой нет.
    pre 20: a # nil
    pre 21: (kind >= 1) & (kind <= MaxKind)
    pre 22: from >= 0
    post 60: (result = -1) or (result >= from) & (result < Count(a))
    post 61: (result = -1) or (Kind(a, result) = kind)
    modifies: -
    example: для текста " kind: a`pre 20: x": Find(a, KPre, 0) = 1
*)
procedure Find*(a: Annotation; kind, from: integer): integer;
  var result, j: integer;
begin
  assert(a # nil, 20);
  assert((kind >= 1) & (kind <= MaxKind), 21);
  assert(from >= 0, 22);
  result := -1; j := from;
  (*@ invariant -: среди клауз [from..j) нет вида kind, если result = -1
      variant: a.n - j
  *)
  while (result = -1) & (j < a.n) do
    if a.items[j].kind = kind then result := j end;
    inc(j)
  end;
  assert((result = -1) or (result >= from) & (result < Count(a)), 60);
  assert((result = -1) or (Kind(a, result) = kind), 61);
  return result
end Find;

(*@ purpose: Разобрать текст аннотации. line и col -- позиция первого знака text в файле.
    pre 20: d # nil
    pre 21: Strings.Length(text) < len(text)
    pre 22: line >= 1
    pre 23: col >= 1
    pre 24: line < max(integer) - Strings.Length(text)
    pre 25: col < max(integer) - Strings.Length(text)
    pre 26: Diag.Total(d) < max(integer) - Strings.Length(text)
    old oldErrors: Diag.Errors(d)
    post 60: result # nil
    post 61: Count(result) <= MaxClauses
    post 62: (Count(result) > 0) or (Diag.Errors(d) > oldErrors)
    post -: клаузы идут в порядке текста; о каждой синтаксической ошибке в d добавлена запись
    modifies: d^
    example: Parse(" kind: adt", 1, 1, d): Count = 1, Kind(0) = KKind, текст "adt"
    example: Parse("", 1, 1, d): Count = 0, Diag.Errors(d) = 1
*)
procedure Parse*(text: array of char; line, col: integer; d: Diag.List): Annotation;
  var result: Annotation; oldErrors, n, lineStart, lineEnd, lineNo, col0: integer; st: State;
begin
  assert(d # nil, 20);
  assert(Strings.Length(text) < len(text), 21);
  assert(line >= 1, 22);
  assert(col >= 1, 23);
  assert(line < max(integer) - Strings.Length(text), 24);
  assert(col < max(integer) - Strings.Length(text), 25);
  assert(Diag.Total(d) < max(integer) - Strings.Length(text), 26);
  oldErrors := Diag.Errors(d);
  n := Strings.Length(text);
  new(result);
  result.n := 0; result.bufLen := 0; new(result.buf, n + 1);
  st.a := result; st.d := d;
  st.open := false; st.reported := false; st.overflow := false;
  lineStart := 0; lineNo := line;
  (*@ invariant -: строки text[0..lineStart) обработаны
      variant: n + 1 - lineStart
  *)
  while lineStart <= n do
    lineEnd := lineStart;
    (*@ invariant -: lineEnd -- индекс не дальше n, text[lineStart..lineEnd) без перевода строки
        variant: n - lineEnd
    *)
    while (lineEnd < n) & (text[lineEnd] # 0AX) do inc(lineEnd) end;
    if lineNo = line then col0 := col else col0 := 1 end;
    ProcessLine(st, text, lineStart, lineEnd, lineNo, col0);
    lineStart := lineEnd + 1; inc(lineNo)
  end;
  Finish(st);
  if (result.n = 0) & ~st.reported then
    Diag.Add(d, Diag.Error, line, col, "empty annotation")
  end;
  assert(result # nil, 60);
  assert(Count(result) <= MaxClauses, 61);
  assert((Count(result) > 0) or (Diag.Errors(d) > oldErrors), 62);
  assert(Valid(result), 100);
  return result
end Parse;

end Annot.
