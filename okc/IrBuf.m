(*@ module: IrBuf
    kind: adt
    purpose: Накопление текста LLVM IR: строки, числа, строковые константы; выдача по частям.
    invariant 100: Valid
    note: Текст хранится в растущем массиве и всегда завершён 0X; сам текст 0X не содержит
      (знаки строковых констант пишет Quoted в виде \XX). Ёмкость не ограничена сверху,
      кроме памяти: генератор выводит текст (Chunk) и очищает его после каждой процедуры.
*)
module IrBuf;

const
  InitSize = 4096;

type
  Chars = pointer to array of char;
  Buf* = pointer to BufDesc;
  BufDesc = record
    n: integer;     (* длина текста: chars[0..n), chars[n] = 0X *)
    chars: Chars
  end;

(*@ purpose: Инвариант типа: массив есть, текст помещается вместе с завершающим 0X.
    modifies: -
*)
procedure Valid(b: Buf): boolean;
begin
  return (b # nil) & (b.chars # nil) & (b.n >= 0) & (b.n < len(b.chars^)) & (b.chars[b.n] = 0X)
end Valid;

(*@ purpose: Длина текста.
    pre 20: Valid(b)
    post 60: result >= 0
    modifies: -
    example: Length(New()) = 0
*)
procedure Length*(b: Buf): integer;
  var result: integer;
begin
  assert(Valid(b), 20);
  result := b.n;
  assert(result >= 0, 60);
  return result
end Length;

(*@ purpose: Пустой текст.
    post 60: Valid(result) & (Length(result) = 0)
    modifies: -
    example: Length(New()) = 0
*)
procedure New*(): Buf;
  var result: Buf;
begin
  new(result);
  new(result.chars, InitSize);
  result.n := 0; result.chars[0] := 0X;
  assert(Valid(result) & (Length(result) = 0), 60);
  return result
end New;

(*@ purpose: Обеспечить место для ещё k знаков и завершающего 0X.
    pre 20: Valid(b)
    pre 21: (k >= 0) & (k < max(integer) div 2 - b.n)
    post 60: b.n + k < len(b.chars^)
    modifies: b^
*)
procedure Reserve(b: Buf; k: integer);
  var bigger: Chars; room, i: integer;
begin
  assert(Valid(b), 20);
  assert((k >= 0) & (k < max(integer) div 2 - b.n), 21);
  if b.n + k >= len(b.chars^) then
    room := len(b.chars^);
    (*@ invariant -: room >= len(b.chars^)
        variant: b.n + k + 1 - room
    *)
    while room <= b.n + k do room := 2 * room end;
    new(bigger, room);
    for i := 0 to b.n do bigger[i] := b.chars[i] end;
    b.chars := bigger
  end;
  assert(b.n + k < len(b.chars^), 60)
end Reserve;

(*@ purpose: Дописать знак c.
    pre 20: Valid(b)
    pre 21: c # 0X
    post 60: Length(b) = oldLen + 1
    old oldLen: Length(b)
    modifies: b^
    example: Char(b, "%") дописывает %
*)
procedure Char*(b: Buf; c: char);
  var oldLen: integer;
begin
  assert(Valid(b), 20);
  assert(c # 0X, 21);
  oldLen := Length(b);
  Reserve(b, 1);
  b.chars[b.n] := c; inc(b.n); b.chars[b.n] := 0X;
  assert(Length(b) = oldLen + 1, 60);
  assert(Valid(b), 100)
end Char;

(*@ purpose: Дописать строку s (до 0X или конца массива).
    pre 20: Valid(b)
    post 60: Length(b) >= oldLen
    old oldLen: Length(b)
    modifies: b^
    example: Str(b, "ret void") дописывает ret void
*)
procedure Str*(b: Buf; s: array of char);
  var oldLen, i: integer;
begin
  assert(Valid(b), 20);
  oldLen := Length(b);
  i := 0;
  (*@ invariant -: s[0..i) дописаны
      variant: len(s) - i
  *)
  while (i < len(s)) & (s[i] # 0X) do Char(b, s[i]); inc(i) end;
  assert(Length(b) >= oldLen, 60)
end Str;

(*@ purpose: Дописать целое v в десятичной записи.
    pre 20: Valid(b)
    post 60: Length(b) > oldLen
    old oldLen: Length(b)
    modifies: b^
    example: Int(b, -12) дописывает -12
*)
procedure Int*(b: Buf; v: longint);
  var oldLen, i: integer; digits: array 20 of char;
begin
  assert(Valid(b), 20);
  oldLen := Length(b);
  if v = min(longint) then Str(b, "-9223372036854775808")
  else
    if v < 0 then Char(b, "-"); v := -v end;
    i := 0;
    (*@ invariant -: digits[0..i) -- младшие цифры v в обратном порядке
        variant: 20 - i
    *)
    repeat
      digits[i] := chr(ord("0") + short(v mod 10)); v := v div 10; inc(i)
    until (v = 0) or (i = 20);
    (*@ invariant -: старшие цифры от digits[i] дописаны
        variant: i
    *)
    while i > 0 do dec(i); Char(b, digits[i]) end
  end;
  assert(Length(b) > oldLen, 60)
end Int;

(*@ purpose: Дописать перевод строки.
    pre 20: Valid(b)
    post 60: Length(b) = oldLen + 1
    old oldLen: Length(b)
    modifies: b^
    example: Ln(b) дописывает 0AX
*)
procedure Ln*(b: Buf);
  var oldLen: integer;
begin
  assert(Valid(b), 20);
  oldLen := Length(b);
  Char(b, 0AX);
  assert(Length(b) = oldLen + 1, 60)
end Ln;

(*@ purpose: Знак c можно записать в строковую константу IR без экранирования.
    modifies: -
    example: Plain("a") = true; Plain(22X) = false
*)
procedure Plain(c: char): boolean;
begin
  return (c >= " ") & (c <= "~") & (c # 22X) & (c # "\")
end Plain;

(*@ purpose: Дописать шестнадцатеричную цифру k.
    pre 20: Valid(b)
    pre 21: (k >= 0) & (k < 16)
    modifies: b^
*)
procedure Hex(b: Buf; k: integer);
begin
  assert(Valid(b), 20);
  assert((k >= 0) & (k < 16), 21);
  if k < 10 then Char(b, chr(ord("0") + k)) else Char(b, chr(ord("A") + k - 10)) end
end Hex;

(*@ purpose: Дописать строковую константу IR c"..." из n первых знаков s и завершающего 0X;
      знаки вне печатных ASCII, кавычка и обратная косая черта пишутся как \XX.
    pre 20: Valid(b)
    pre 21: (n >= 0) & (n <= len(s))
    post 60: Length(b) >= oldLen + 6
    old oldLen: Length(b)
    modifies: b^
    example: Quoted(b, "a", 1) дописывает c"a\00"
*)
procedure Quoted*(b: Buf; s: array of char; n: integer);
  var oldLen, i: integer;
begin
  assert(Valid(b), 20);
  assert((n >= 0) & (n <= len(s)), 21);
  oldLen := Length(b);
  Str(b, "c");
  Char(b, 22X);
  for i := 0 to n - 1 do
    if Plain(s[i]) then Char(b, s[i])
    else Char(b, "\"); Hex(b, ord(s[i]) div 16); Hex(b, ord(s[i]) mod 16)
    end
  end;
  Str(b, "\00");
  Char(b, 22X);
  assert(Length(b) >= oldLen + 6, 60)
end Quoted;

(*@ purpose: Дописать текст src в dst и очистить src.
    pre 20: Valid(dst) & Valid(src)
    pre 21: dst # src
    post 60: (Length(dst) = oldLen + oldSrc) & (Length(src) = 0)
    old oldLen: Length(dst)
    old oldSrc: Length(src)
    modifies: dst^, src^
    example: отложенные описания констант переносятся в основной текст
*)
procedure Move*(dst, src: Buf);
  var oldLen, oldSrc: integer;
begin
  assert(Valid(dst) & Valid(src), 20);
  assert(dst # src, 21);
  oldLen := Length(dst);
  oldSrc := Length(src);
  Str(dst, src.chars^);
  src.n := 0; src.chars[0] := 0X;
  assert((Length(dst) = oldLen + oldSrc) & (Length(src) = 0), 60)
end Move;

(*@ purpose: Текст в s (усекается до len(s) - 1 знаков).
    pre 20: Valid(b)
    pre 21: len(s) >= 1
    modifies: s
    example: для текста "ret void" и s из 4 знаков s = "ret"
*)
procedure Get*(b: Buf; var s: array of char);
  var i: integer;
begin
  assert(Valid(b), 20);
  assert(len(s) >= 1, 21);
  i := 0;
  (*@ invariant -: s[0..i) -- начало текста
      variant: len(s) - i
  *)
  while (i < b.n) & (i < len(s) - 1) do s[i] := b.chars[i]; inc(i) end;
  s[i] := 0X
end Get;

(*@ purpose: Скопировать в s не более len(s) - 1 знаков текста начиная с from (с 0X в
      конце); число скопированных знаков -- результат. Так текст выводится по частям.
    pre 20: Valid(b)
    pre 21: (from >= 0) & (from <= Length(b))
    pre 22: len(s) >= 2
    post 60: (result >= 0) & (result <= Length(b) - from)
    post 61: (result = Length(b) - from) or (result = len(s) - 1)
    modifies: s
    example: для текста "abcdef", from = 2 и s из 3 знаков: s = "cd", результат 2
*)
procedure Chunk*(b: Buf; from: integer; var s: array of char): integer;
  var result: integer;
begin
  assert(Valid(b), 20);
  assert((from >= 0) & (from <= Length(b)), 21);
  assert(len(s) >= 2, 22);
  result := 0;
  (*@ invariant -: s[0..result) = текст[from..from + result)
      variant: len(s) - result
  *)
  while (from + result < b.n) & (result < len(s) - 1) do
    s[result] := b.chars[from + result]; inc(result)
  end;
  s[result] := 0X;
  assert((result >= 0) & (result <= Length(b) - from), 60);
  assert((result = Length(b) - from) or (result = len(s) - 1), 61);
  return result
end Chunk;

(*@ purpose: Очистить текст.
    pre 20: Valid(b)
    post 60: Length(b) = 0
    modifies: b^
    example: после Clear(b) Length(b) = 0
*)
procedure Clear*(b: Buf);
begin
  assert(Valid(b), 20);
  b.n := 0; b.chars[0] := 0X;
  assert(Length(b) = 0, 60)
end Clear;

end IrBuf.
