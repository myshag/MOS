(*@ module: Names
    kind: adt
    purpose: Таблица имён: каждому различному тексту имени соответствует один номер.
    invariant 100: Valid
    note: Номера выдаются с 0 по порядку первого появления текста. Одинаковые тексты имеют
      один номер, поэтому имена сравниваются как числа. Ёмкость фиксирована: MaxNames имён
      и MaxChars знаков; перед Intern вызывающий проверяет CanIntern.
*)
module Names;

import Strings;

const
  MaxNames* = 30000;      (* наибольшее число имён *)
  MaxChars* = 600000;     (* наибольший суммарный размер текстов с завершающими 0X *)
  HashSize = 65536;       (* число ячеек хеш-таблицы; больше MaxNames, степень двойки *)
  Empty = -1;             (* пустая ячейка хеш-таблицы *)

type
  Table* = pointer to TableDesc;
  Ints = pointer to array of integer;
  Chars = pointer to array of char;
  TableDesc = record
    n: integer;           (* число имён: offs[0..n) *)
    nchars: integer;      (* занято в chars *)
    offs: Ints;           (* начало текста имени в chars *)
    chars: Chars;
    slots: Ints           (* хеш-таблица: номер имени или Empty *)
  end;

(*@ purpose: Инвариант типа: пулы на месте, счётчики в пределах.
    modifies: -
*)
procedure Valid(t: Table): boolean;
begin
  return (t # nil) & (t.offs # nil) & (t.chars # nil) & (t.slots # nil)
    & (t.n >= 0) & (t.n <= MaxNames) & (t.n <= len(t.offs^))
    & (t.nchars >= 0) & (t.nchars <= MaxChars) & (t.nchars <= len(t.chars^))
    & (len(t.slots^) = HashSize)
end Valid;

(*@ purpose: Пустая таблица.
    post 60: result # nil
    post 61: Count(result) = 0
    modifies: -
    example: Count(New()) = 0
*)
procedure New*(): Table;
  var result: Table; k: integer;
begin
  new(result);
  new(result.offs, MaxNames); new(result.chars, MaxChars); new(result.slots, HashSize);
  result.n := 0; result.nchars := 0;
  for k := 0 to HashSize - 1 do result.slots[k] := Empty end;
  assert(result # nil, 60);
  assert(Count(result) = 0, 61);
  assert(Valid(result), 100);
  return result
end New;

(*@ purpose: Число имён в таблице; номера имён -- 0 .. Count - 1.
    pre 20: t # nil
    post 60: (result >= 0) & (result <= MaxNames)
    modifies: -
    example: Count(New()) = 0
*)
procedure Count*(t: Table): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  result := t.n;
  assert((result >= 0) & (result <= MaxNames), 60);
  return result
end Count;

(*@ purpose: Длина текста имени номер i.
    pre 20: t # nil
    pre 21: (i >= 0) & (i < Count(t))
    post 60: result > 0
    modifies: -
    example: после Intern(t, "abc") вернувшего i: Length(t, i) = 3
*)
procedure Length*(t: Table; i: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((i >= 0) & (i < Count(t)), 21);
  if i + 1 < t.n then result := t.offs[i + 1] - t.offs[i] - 1
  else result := t.nchars - t.offs[i] - 1
  end;
  assert(result > 0, 60);
  return result
end Length;

(*@ purpose: Скопировать текст имени номер i в s.
    pre 20: t # nil
    pre 21: (i >= 0) & (i < Count(t))
    pre 22: len(s) > Length(t, i)
    post 60: Strings.Length(s) = Length(t, i)
    modifies: s
    example: после Intern(t, "abc") вернувшего i: Get(t, i, s) даёт s = "abc"
*)
procedure Get*(t: Table; i: integer; var s: array of char);
  var slen, j: integer;
begin
  assert(t # nil, 20);
  assert((i >= 0) & (i < Count(t)), 21);
  assert(len(s) > Length(t, i), 22);
  slen := Length(t, i);
  j := 0;
  (*@ invariant -: s[0..j) -- первые j знаков имени i
      variant: slen - j
  *)
  while j < slen do s[j] := t.chars[t.offs[i] + j]; inc(j) end;
  s[slen] := 0X;
  assert(Strings.Length(s) = Length(t, i), 60)
end Get;

(*@ purpose: Начальная ячейка хеш-таблицы для текста s.
    pre 20: Strings.Length(s) < len(s)
    post 60: (result >= 0) & (result < HashSize)
    modifies: -
    example: Hash("a") лежит в 0 .. HashSize - 1
*)
procedure Hash(s: array of char): integer;
  var result, k: integer;
begin
  assert(Strings.Length(s) < len(s), 20);
  result := 0; k := 0;
  (*@ invariant -: result -- хеш знаков s[0..k), в пределах таблицы
      variant: len(s) - k
  *)
  while (k < len(s)) & (s[k] # 0X) do
    result := (result * 31 + ord(s[k])) mod HashSize;
    inc(k)
  end;
  assert((result >= 0) & (result < HashSize), 60);
  return result
end Hash;

(*@ purpose: Проверить, что имя номер i имеет текст s.
    pre 20: t # nil
    pre 21: (i >= 0) & (i < Count(t))
    modifies: -
    example: после Intern(t, "ab") вернувшего i: Same(t, i, "ab") = true
*)
procedure Same(t: Table; i: integer; s: array of char): boolean;
  var result: boolean; k, base: integer;
begin
  assert(t # nil, 20);
  assert((i >= 0) & (i < Count(t)), 21);
  result := Length(t, i) = Strings.Length(s);
  base := t.offs[i]; k := 0;
  (*@ invariant -: result -- первые k знаков совпали, если длины равны
      variant: len(s) - k
  *)
  while result & (k < len(s)) & (s[k] # 0X) do
    result := t.chars[base + k] = s[k];
    inc(k)
  end;
  return result
end Same;

(*@ purpose: Номер имени с текстом s или -1, если такого имени нет.
    pre 20: t # nil
    pre 21: (Strings.Length(s) > 0) & (Strings.Length(s) < len(s))
    post 60: (result >= -1) & (result < Count(t))
    modifies: -
    example: Find(New(), "x") = -1
*)
procedure Find*(t: Table; s: array of char): integer;
  var result, h, k: integer;
begin
  assert(t # nil, 20);
  assert((Strings.Length(s) > 0) & (Strings.Length(s) < len(s)), 21);
  result := -1;
  h := Hash(s); k := 0;
  (*@ invariant -: result -- номер найденного имени или -1; h -- текущая ячейка
      variant: HashSize - k
  *)
  while (result < 0) & (k < HashSize) & (t.slots[h] # Empty) do
    if Same(t, t.slots[h], s) then result := t.slots[h] end;
    h := (h + 1) mod HashSize;
    inc(k)
  end;
  assert((result >= -1) & (result < Count(t)), 60);
  return result
end Find;

(*@ purpose: В таблицу можно добавить имя с текстом s.
    pre 20: t # nil
    post -: имён меньше MaxNames и тексты с s помещаются в MaxChars
    modifies: -
    example: CanIntern(New(), "x") = true
*)
procedure CanIntern*(t: Table; s: array of char): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  result := (t.n < MaxNames) & (t.nchars + Strings.Length(s) + 1 <= MaxChars);
  return result
end CanIntern;

(*@ purpose: Номер имени с текстом s; новое имя добавляется, если его не было.
    pre 20: t # nil
    pre 21: (Strings.Length(s) > 0) & (Strings.Length(s) < len(s))
    pre 22: (Find(t, s) >= 0) or CanIntern(t, s)
    old oldCount: Count(t)
    post 60: (result >= 0) & (result < Count(t))
    post 61: Length(t, result) = Strings.Length(s)
    post 62: (Count(t) = oldCount) or (Count(t) = oldCount + 1)
    modifies: t^
    example: Intern(t, "a") = Intern(t, "a")
*)
procedure Intern*(t: Table; s: array of char): integer;
  var result, oldCount, h, k, slen: integer;
begin
  assert(t # nil, 20);
  assert((Strings.Length(s) > 0) & (Strings.Length(s) < len(s)), 21);
  assert((Find(t, s) >= 0) or CanIntern(t, s), 22);
  oldCount := Count(t);
  result := Find(t, s);
  if result < 0 then
    slen := Strings.Length(s);
    for k := 0 to slen do t.chars[t.nchars + k] := s[k] end;
    t.offs[t.n] := t.nchars;
    t.nchars := t.nchars + slen + 1;
    result := t.n; inc(t.n);
    h := Hash(s);
    k := 0;
    (*@ invariant -: h -- ячейка в пределах таблицы, пройдено k ячеек
        variant: HashSize - k
    *)
    while (t.slots[h] # Empty) & (k < HashSize) do h := (h + 1) mod HashSize; inc(k) end;
    t.slots[h] := result
  end;
  assert((result >= 0) & (result < Count(t)), 60);
  assert(Length(t, result) = Strings.Length(s), 61);
  assert((Count(t) = oldCount) or (Count(t) = oldCount + 1), 62);
  assert(Valid(t), 100);
  return result
end Intern;

end Names.
