(*@ module: Scan
    kind: adt
    purpose: Разбиение исходного текста Оберона-2 на лексемы.
    invariant 100: Valid
    note: Лексика -- полный Оберон-2, чтобы линтер мог сообщать о запрещённых словах
      (loop, with и т. п.). Комментарии вкладываются и пропускаются; комментарий, у которого
      сразу за открывающей скобкой стоит @, выдаётся лексемой Annotation.
      Позиции считаются в байтах.
*)
module Scan;

import Diag, Strings;

const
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
  Colon* = 35; Arrow* = 36;   (* -> в контрактах (PROCESSES.md) *)

  (* ключевые слова *)
  KwArray* = 40; KwBegin* = 41; KwBy* = 42; KwCase* = 43; KwConst* = 44; KwDiv* = 45;
  KwDo* = 46; KwElse* = 47; KwElsif* = 48; KwEnd* = 49; KwExit* = 50; KwFor* = 51;
  KwIf* = 52; KwImport* = 53; KwIn* = 54; KwIs* = 55; KwLoop* = 56; KwMod* = 57;
  KwModule* = 58; KwNil* = 59; KwOf* = 60; KwOr* = 61; KwPointer* = 62;
  KwProcedure* = 63; KwRecord* = 64; KwRepeat* = 65; KwReturn* = 66; KwThen* = 67;
  KwTo* = 68; KwType* = 69; KwUntil* = 70; KwVar* = 71; KwWhile* = 72; KwWith* = 73;
  (* расширение: процессы и каналы (PROCESSES.md) *)
  KwClient* = 74; KwContract* = 75; KwLinear* = 76; KwRest* = 77; KwSelect* = 78;
  KwServer* = 79; KwSpawn* = 80;

  MaxKind* = 80;      (* наибольший код вида лексемы *)

type
  Scanner* = pointer to ScannerDesc;
  Text = pointer to array of char;
  ScannerDesc = record
    src: Text;                        (* исходный текст; src[size] = 0X *)
    size: integer;                    (* длина текста без 0X *)
    pos: integer;                     (* индекс первого непрочитанного знака *)
    line, col: integer;               (* позиция src[pos] *)
    kind: integer;                    (* вид текущей лексемы *)
    offset: integer;                  (* индекс начала текущей лексемы *)
    tokLine, tokCol: integer;         (* позиция начала текущей лексемы *)
    lexLen: integer;                  (* длина текста лексемы *)
    lex: array MaxLexeme of char;     (* текст лексемы с 0X *)
    intVal: longint                   (* значение лексемы Int или Char *)
  end;

(*@ purpose: Инвариант типа: позиции в пределах текста, лексема согласована.
    modifies: -
*)
procedure Valid(s: Scanner): boolean;
begin
  return (s # nil) & (s.src # nil) & (s.size >= 0) & (len(s.src^) = s.size + 1)
    & (s.src[s.size] = 0X)
    & (s.offset >= 0) & (s.offset <= s.pos) & (s.pos <= s.size)
    & (s.line >= 1) & (s.col >= 1) & (s.tokLine >= 1) & (s.tokCol >= 1)
    & (s.kind >= Eof) & (s.kind <= MaxKind)
    & (s.lexLen >= 0) & (s.lexLen < MaxLexeme) & (s.lex[s.lexLen] = 0X)
    & ((s.intVal >= 0) or (s.kind = Int))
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

(*@ purpose: Знак в позиции pos + k или 0X за концом текста.
    pre 20: k >= 0
    modifies: -
*)
procedure Peek(s: Scanner; k: integer): char;
  var result: char;
begin
  assert(k >= 0, 20);
  if s.pos + k < s.size then result := s.src[s.pos + k] else result := 0X end;
  return result
end Peek;

(*@ purpose: Сдвинуться на один знак, учитывая строку и столбец.
    pre 20: s.pos < s.size
    modifies: s^
*)
procedure Advance(s: Scanner);
begin
  assert(s.pos < s.size, 20);
  if s.src[s.pos] = 0AX then inc(s.line); s.col := 1 else inc(s.col) end;
  inc(s.pos)
end Advance;

(*@ purpose: Дописать c к тексту лексемы; если места нет, поднять tooLong.
    modifies: s^, tooLong
*)
procedure Append(s: Scanner; c: char; var tooLong: boolean);
  var full: boolean;
begin
  full := s.lexLen >= MaxLexeme - 1;
  if ~full then
    s.lex[s.lexLen] := c; inc(s.lexLen); s.lex[s.lexLen] := 0X
  end;
  tooLong := tooLong or full
end Append;

(*@ purpose: Дописать текущий знак к лексеме и сдвинуться.
    pre 20: s.pos < s.size
    modifies: s^, tooLong
*)
procedure Take(s: Scanner; var tooLong: boolean);
begin
  assert(s.pos < s.size, 20);
  Append(s, s.src[s.pos], tooLong);
  Advance(s)
end Take;

(*@ purpose: Объявить текущую лексему ошибочной; диагностика добавляется один раз.
    modifies: s^, d^
*)
procedure Fail(s: Scanner; d: Diag.List; msg: array of char);
begin
  s.intVal := 0;
  if s.kind # Illegal then
    s.kind := Illegal;
    Diag.Add(d, Diag.Error, s.tokLine, s.tokCol, msg)
  end
end Fail;

(*@ purpose: Вид лексемы для слова w: ключевое слово или Ident.
    modifies: -
*)
procedure KeywordKind(w: array of char): integer;
  var result: integer;
begin
  result := Ident;
  if w = "array" then result := KwArray elsif w = "begin" then result := KwBegin
  elsif w = "by" then result := KwBy elsif w = "case" then result := KwCase
  elsif w = "const" then result := KwConst elsif w = "div" then result := KwDiv
  elsif w = "do" then result := KwDo elsif w = "else" then result := KwElse
  elsif w = "elsif" then result := KwElsif elsif w = "end" then result := KwEnd
  elsif w = "exit" then result := KwExit elsif w = "for" then result := KwFor
  elsif w = "if" then result := KwIf elsif w = "import" then result := KwImport
  elsif w = "in" then result := KwIn elsif w = "is" then result := KwIs
  elsif w = "loop" then result := KwLoop elsif w = "mod" then result := KwMod
  elsif w = "module" then result := KwModule elsif w = "nil" then result := KwNil
  elsif w = "of" then result := KwOf elsif w = "or" then result := KwOr
  elsif w = "pointer" then result := KwPointer elsif w = "procedure" then result := KwProcedure
  elsif w = "record" then result := KwRecord elsif w = "repeat" then result := KwRepeat
  elsif w = "return" then result := KwReturn elsif w = "then" then result := KwThen
  elsif w = "to" then result := KwTo elsif w = "type" then result := KwType
  elsif w = "until" then result := KwUntil elsif w = "var" then result := KwVar
  elsif w = "while" then result := KwWhile elsif w = "with" then result := KwWith
  elsif w = "client" then result := KwClient elsif w = "contract" then result := KwContract
  elsif w = "linear" then result := KwLinear elsif w = "rest" then result := KwRest
  elsif w = "select" then result := KwSelect elsif w = "server" then result := KwServer
  elsif w = "spawn" then result := KwSpawn
  end;
  return result
end KeywordKind;

(*@ purpose: Прочитать идентификатор или ключевое слово.
    pre 20: IsLetter(s.src[s.pos])
    modifies: s^, d^
*)
procedure ReadIdent(s: Scanner; d: Diag.List);
  var tooLong: boolean;
begin
  assert(IsLetter(s.src[s.pos]), 20);
  tooLong := false;
  (*@ invariant -: лексема -- прочитанная часть идентификатора
      variant: s.size - s.pos
  *)
  while IsLetter(s.src[s.pos]) or IsDigit(s.src[s.pos]) do Take(s, tooLong) end;
  if tooLong then Fail(s, d, "identifier too long") else s.kind := KeywordKind(s.lex) end
end ReadIdent;

(*@ purpose: Вычислить значение первых n знаков лексемы в системе base. Шестнадцатеричное число
      из 16 значащих цифр со старшей цифрой 8..F -- отрицательное longint в дополнительном
      коде, как в obc (8000000000000000H = min(longint)).
    pre 20: (base = 10) or (base = 16)
    pre 21: (n >= 0) & (n <= s.lexLen)
    post -: при переполнении лексема объявлена ошибочной
    modifies: s^, d^
*)
procedure SetValue(s: Scanner; d: Diag.List; base, n: integer);
  var i, digit: integer; v: longint; over: boolean; c: char;
begin
  assert((base = 10) or (base = 16), 20);
  assert((n >= 0) & (n <= s.lexLen), 21);
  v := 0; over := false; i := 0;
  (*@ invariant -: s.lex[0..i) -- ведущие нули
      variant: n - i
  *)
  while (i < n - 1) & (s.lex[i] = "0") do inc(i) end;
  if (base = 16) & (n - i = 16) & (s.lex[i] >= "8") then
    c := s.lex[i];
    if IsDigit(c) then digit := ord(c) - ord("0") else digit := ord(c) - ord("A") + 10 end;
    v := digit - 16; inc(i)
  end;
  (*@ invariant -: ~over => v = значение s.lex[0..i) (с поправкой на знак); |v| в пределах longint
      variant: n - i
  *)
  while i < n do
    c := s.lex[i];
    if IsDigit(c) then digit := ord(c) - ord("0") else digit := ord(c) - ord("A") + 10 end;
    if v < 0 then v := v * base + digit
    elsif v > (max(longint) - digit) div base then over := true
    else v := v * base + digit
    end;
    inc(i)
  end;
  if over then Fail(s, d, "number too large") else s.intVal := v end
end SetValue;

(*@ purpose: Дописать к лексеме подряд идущие десятичные цифры; tooLong только поднимается.
    modifies: s^, tooLong
*)
procedure TakeDigits(s: Scanner; var tooLong: boolean);
begin
  (*@ invariant -: прочитанные цифры дописаны к лексеме
      variant: s.size - s.pos
  *)
  while IsDigit(s.src[s.pos]) do Take(s, tooLong) end
end TakeDigits;

(*@ purpose: Прочитать вещественное число; целая часть уже в лексеме, текущий знак -- точка.
    pre 20: s.src[s.pos] = "."
    modifies: s^, tooLong
*)
procedure TakeReal(s: Scanner; var tooLong: boolean);
  var c: char;
begin
  assert(s.src[s.pos] = ".", 20);
  Take(s, tooLong);
  TakeDigits(s, tooLong);
  c := s.src[s.pos];
  if (c = "E") or (c = "D") then
    Take(s, tooLong);
    c := s.src[s.pos];
    if (c = "+") or (c = "-") then Take(s, tooLong) end
  end
end TakeReal;

(*@ purpose: Прочитать число: целое, вещественное или код знака.
    pre 20: IsDigit(s.src[s.pos])
    modifies: s^, d^
*)
procedure ReadNumber(s: Scanner; d: Diag.List);
  var tooLong, hex, expOk: boolean; c: char;
begin
  assert(IsDigit(s.src[s.pos]), 20);
  tooLong := false; hex := false; c := s.src[s.pos];
  (*@ invariant -: лексема -- прочитанные шестнадцатеричные цифры; hex -- среди них есть буква
      variant: s.size - s.pos
  *)
  while IsDigit(c) or (c >= "A") & (c <= "F") do
    hex := hex or ~IsDigit(c); Take(s, tooLong); c := s.src[s.pos]
  end;
  if (c = ".") & (Peek(s, 1) # ".") then
    s.kind := Real;
    TakeReal(s, tooLong);
    c := s.lex[s.lexLen - 1];
    expOk := IsDigit(s.src[s.pos]) or (c # "E") & (c # "D") & (c # "+") & (c # "-");
    TakeDigits(s, tooLong);
    if hex then Fail(s, d, "hexadecimal digit in real number")
    elsif ~expOk then Fail(s, d, "digit expected in exponent")
    end
  elsif (c = "H") or (c = "X") then
    Take(s, tooLong);
    if c = "H" then s.kind := Int else s.kind := Char end;
    if ~tooLong then SetValue(s, d, 16, s.lexLen - 1) end;
    if (s.kind = Char) & ((s.intVal < 0) or (s.intVal > 255)) then
      Fail(s, d, "character code too large")
    end
  elsif hex then
    Fail(s, d, "H or X expected after hexadecimal digits")
  else
    s.kind := Int;
    if ~tooLong then SetValue(s, d, 10, s.lexLen) end
  end;
  if tooLong then Fail(s, d, "number too long") end
end ReadNumber;

(*@ purpose: Прочитать строку в кавычках; текст лексемы -- без кавычек.
    pre 20: (s.src[s.pos] = 22X) or (s.src[s.pos] = "'")
    post -: строка с переводом строки читается до закрывающей кавычки и объявляется ошибочной
    modifies: s^, d^
*)
procedure ReadString(s: Scanner; d: Diag.List);
  var q, c: char; tooLong, nl: boolean;
begin
  assert((s.src[s.pos] = 22X) or (s.src[s.pos] = "'"), 20);
  q := s.src[s.pos]; Advance(s);
  s.kind := String; tooLong := false; nl := false; c := s.src[s.pos];
  (*@ invariant -: лексема -- прочитанная часть строки
      variant: s.size - s.pos
  *)
  while (c # q) & (c # 0X) do
    nl := nl or (c = 0AX); Take(s, tooLong); c := s.src[s.pos]
  end;
  if c = 0X then Fail(s, d, "string not terminated") else Advance(s) end;
  if nl then Fail(s, d, "line break in string")
  elsif tooLong then Fail(s, d, "string too long")
  end
end ReadString;

(*@ purpose: Прочитать комментарий после открывающей скобки (у аннотации -- и после @),
      учитывая вложенность; при collect его текст собирается в лексему.
    post -: isClosed -- комментарий закрыт, pos -- за ним; иначе pos = size
    modifies: s^, isClosed, tooLong
*)
procedure ReadComment(s: Scanner; collect: boolean; var isClosed, tooLong: boolean);
  var depth: integer; c, n: char;
begin
  depth := 1; tooLong := false;
  (*@ invariant -: depth -- число незакрытых комментариев
      variant: s.size - s.pos
  *)
  while (depth > 0) & (s.pos < s.size) do
    c := s.src[s.pos]; n := Peek(s, 1);
    if (c = "(") & (n = "*") or (c = "*") & (n = ")") then
      if c = "(" then inc(depth) else dec(depth) end;
      if collect & (depth > 0) then Append(s, c, tooLong); Append(s, n, tooLong) end;
      Advance(s); Advance(s)
    else
      if collect then Append(s, c, tooLong) end;
      Advance(s)
    end
  end;
  isClosed := depth = 0
end ReadComment;

(*@ purpose: Прочитать операцию или разделитель; иной знак -- ошибка.
    pre 20: s.pos < s.size
    modifies: s^, d^
*)
procedure ReadSymbol(s: Scanner; d: Diag.List);
  var c, n: char; tooLong: boolean;
begin
  assert(s.pos < s.size, 20);
  tooLong := false; c := s.src[s.pos]; n := Peek(s, 1);
  Take(s, tooLong);
  case c of
    "+": s.kind := Plus
  | "-": if n = ">" then Take(s, tooLong); s.kind := Arrow else s.kind := Minus end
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
  | ".": if n = "." then Take(s, tooLong); s.kind := Upto else s.kind := Dot end
  | ":": if n = "=" then Take(s, tooLong); s.kind := Becomes else s.kind := Colon end
  | "<": if n = "=" then Take(s, tooLong); s.kind := Leq else s.kind := Lss end
  | ">": if n = "=" then Take(s, tooLong); s.kind := Geq else s.kind := Gtr end
  else
    Fail(s, d, "illegal character")
  end
end ReadSymbol;

(*@ purpose: Текущий знак начинает пробельный промежуток или комментарий (не аннотацию).
    modifies: -
*)
procedure AtBlank(s: Scanner): boolean;
  var c: char;
begin
  c := s.src[s.pos];
  return (c # 0X) & (c <= " ") or (c = "(") & (Peek(s, 1) = "*") & (Peek(s, 2) # "@")
end AtBlank;

(*@ purpose: Пропустить пробельные знаки и комментарии; о незакрытом комментарии
      сообщить в d.
    modifies: s^, d^
*)
procedure SkipBlanks(s: Scanner; d: Diag.List);
  var isClosed, tooLong: boolean; line, col: integer;
begin
  (*@ invariant -: пропущенные знаки -- пробельные или комментарии
      variant: s.size - s.pos
  *)
  while AtBlank(s) do
    if s.src[s.pos] <= " " then
      Advance(s)
    else
      line := s.line; col := s.col;
      Advance(s); Advance(s);
      ReadComment(s, false, isClosed, tooLong);
      if ~isClosed then Diag.Add(d, Diag.Error, line, col, "comment not terminated") end
    end
  end
end SkipBlanks;

(*@ purpose: Прочитать очередную лексему, начиная с pos.
    modifies: s^, d^
*)
procedure Read(s: Scanner; d: Diag.List);
  var c: char; isClosed, tooLong: boolean;
begin
  SkipBlanks(s, d);
  s.offset := s.pos; s.tokLine := s.line; s.tokCol := s.col;
  s.kind := Eof; s.lexLen := 0; s.lex[0] := 0X; s.intVal := 0;
  c := s.src[s.pos];
  if c = 0X then
    s.kind := Eof
  elsif IsLetter(c) then
    ReadIdent(s, d)
  elsif IsDigit(c) then
    ReadNumber(s, d)
  elsif (c = 22X) or (c = "'") then
    ReadString(s, d)
  elsif (c = "(") & (Peek(s, 1) = "*") then
    Advance(s); Advance(s); Advance(s);
    s.kind := Annotation;
    ReadComment(s, true, isClosed, tooLong);
    if ~isClosed then Fail(s, d, "annotation not terminated")
    elsif tooLong then Fail(s, d, "annotation too long")
    end
  else
    ReadSymbol(s, d)
  end
end Read;

(*@ purpose: Вид текущей лексемы.
    pre 20: s # nil
    post 60: (result >= Eof) & (result <= MaxKind)
    modifies: -
    example: для текста "x" сразу после New: Kind(s) = Ident
*)
procedure Kind*(s: Scanner): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  result := s.kind;
  assert((result >= Eof) & (result <= MaxKind), 60);
  return result
end Kind;

(*@ purpose: Строка начала текущей лексемы (с 1).
    pre 20: s # nil
    post 60: result >= 1
    modifies: -
    example: для текста "a" 0AX "  b" после одного Next: Line(s) = 2
*)
procedure Line*(s: Scanner): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  result := s.tokLine;
  assert(result >= 1, 60);
  return result
end Line;

(*@ purpose: Столбец начала текущей лексемы (с 1, в байтах).
    pre 20: s # nil
    post 60: result >= 1
    modifies: -
    example: для текста "a" 0AX "  b" после одного Next: Col(s) = 3
*)
procedure Col*(s: Scanner): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  result := s.tokCol;
  assert(result >= 1, 60);
  return result
end Col;

(*@ purpose: Длина исходного текста в байтах.
    pre 20: s # nil
    post 60: result >= 0
    modifies: -
    example: Size(New("ab", d)) = 2
*)
procedure Size*(s: Scanner): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  result := s.size;
  assert(result >= 0, 60);
  return result
end Size;

(*@ purpose: Индекс начала текущей лексемы в тексте; у Eof он равен Size(s).
    pre 20: s # nil
    post 60: (result >= 0) & (result <= Size(s))
    post 61: (Kind(s) # Eof) or (result = Size(s))
    modifies: -
    example: для текста "  x" сразу после New: Offset(s) = 2
*)
procedure Offset*(s: Scanner): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  result := s.offset;
  assert((result >= 0) & (result <= Size(s)), 60);
  assert((Kind(s) # Eof) or (result = Size(s)), 61);
  return result
end Offset;

(*@ purpose: Длина текста текущей лексемы.
    pre 20: s # nil
    post 60: (result >= 0) & (result < MaxLexeme)
    post 61: (Kind(s) # Eof) or (result = 0)
    modifies: -
    example: для текста "'abc'" сразу после New: LexemeLength(s) = 3
*)
procedure LexemeLength*(s: Scanner): integer;
  var result: integer;
begin
  assert(s # nil, 20);
  result := s.lexLen;
  assert((result >= 0) & (result < MaxLexeme), 60);
  assert((Kind(s) # Eof) or (result = 0), 61);
  return result
end LexemeLength;

(*@ purpose: Скопировать текст текущей лексемы в t.
    pre 20: s # nil
    pre 21: len(t) > LexemeLength(s)
    post 60: Strings.Length(t) = LexemeLength(s)
    post -: t -- лексема как в тексте; у String без кавычек, у Annotation без скобок
      комментария и знака @; у Illegal -- прочитанная часть, возможно усечённая
    modifies: t
    example: для текста "module" сразу после New: t = "module"
*)
procedure GetLexeme*(s: Scanner; var t: array of char);
begin
  assert(s # nil, 20);
  assert(len(t) > LexemeLength(s), 21);
  copy(s.lex, t);
  assert(Strings.Length(t) = LexemeLength(s), 60)
end GetLexeme;

(*@ purpose: Значение текущей лексемы Int или Char.
    pre 20: s # nil
    pre 21: (Kind(s) = Int) or (Kind(s) = Char)
    post 60: (result >= 0) or (Kind(s) = Int)
    post 61: (Kind(s) # Char) or (result <= 255)
    modifies: -
    example: для текста "0FFH": IntValue(s) = 255; для "41X": IntValue(s) = 65
*)
procedure IntValue*(s: Scanner): longint;
  var result: longint;
begin
  assert(s # nil, 20);
  assert((Kind(s) = Int) or (Kind(s) = Char), 21);
  result := s.intVal;
  assert((result >= 0) or (Kind(s) = Int), 60);
  assert((Kind(s) # Char) or (result <= 255), 61);
  return result
end IntValue;

(*@ purpose: Создать сканер текста src и прочитать первую лексему.
      Ошибки (недопустимый знак, незакрытая строка или комментарий, слишком большое число,
      слишком длинная лексема) добавляются в d как Diag.Error.
    pre 20: d # nil
    pre 21: Strings.Length(src) < len(src)
    pre 22: Diag.Total(d) < max(integer) - Strings.Length(src)
    old oldErrors: Diag.Errors(d)
    post 60: result # nil
    post 61: Size(result) = Strings.Length(src)
    post 62: (Kind(result) # Illegal) or (Diag.Errors(d) > oldErrors)
    post -: текущая лексема -- первая лексема src
    modifies: d^
    example: New("", d): Kind(s) = Eof, Diag.Errors(d) = 0
    example: New("$", d): Kind(s) = Illegal, Diag.Errors(d) = 1
*)
procedure New*(src: array of char; d: Diag.List): Scanner;
  var result: Scanner; oldErrors: integer;
begin
  assert(d # nil, 20);
  assert(Strings.Length(src) < len(src), 21);
  assert(Diag.Total(d) < max(integer) - Strings.Length(src), 22);
  oldErrors := Diag.Errors(d);
  new(result);
  result.size := Strings.Length(src);
  new(result.src, result.size + 1);
  copy(src, result.src^);
  result.pos := 0; result.line := 1; result.col := 1;
  Read(result, d);
  assert(result # nil, 60);
  assert(Size(result) = Strings.Length(src), 61);
  assert((Kind(result) # Illegal) or (Diag.Errors(d) > oldErrors), 62);
  assert(Valid(result), 100);
  return result
end New;

(*@ purpose: Перейти к следующей лексеме.
    pre 20: s # nil
    pre 21: d # nil
    pre 22: Kind(s) # Eof
    pre 23: Diag.Total(d) < max(integer) - Size(s)
    old oldOffset: Offset(s)
    old oldErrors: Diag.Errors(d)
    post 60: Offset(s) > oldOffset
    post 61: (Kind(s) # Illegal) or (Diag.Errors(d) > oldErrors)
    post -: текущая лексема -- следующая за прежней; незакрытый комментарий даёт ошибку в d
      и лексему Eof
    modifies: s^, d^
    example: для текста "1..5": Int, Next, Upto, Next, Int, Next, Eof
*)
procedure Next*(s: Scanner; d: Diag.List);
  var oldOffset, oldErrors: integer;
begin
  assert(s # nil, 20);
  assert(d # nil, 21);
  assert(Kind(s) # Eof, 22);
  assert(Diag.Total(d) < max(integer) - Size(s), 23);
  oldOffset := Offset(s);
  oldErrors := Diag.Errors(d);
  Read(s, d);
  assert(Offset(s) > oldOffset, 60);
  assert((Kind(s) # Illegal) or (Diag.Errors(d) > oldErrors), 61);
  assert(Valid(s), 100)
end Next;

end Scan.
