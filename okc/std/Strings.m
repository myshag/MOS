(*@ module: Strings
    kind: lib
    purpose: Строки -- массивы знаков, завершённые 0X: длина, вставка, удаление, выделение,
      поиск, заглавные буквы, сравнение.
    note: Поведение совпадает с библиотекой obc знак в знак, включая усечение по размеру
      приёмника. Выход за границы массива (неверная позиция, строка без 0X) -- ошибка индекса,
      как в obc; предусловий-утверждений нет, чтобы ошибка была той же.
*)
module Strings;

(*@ purpose: Длина строки s: число знаков до первого 0X (или len(s), если 0X нет).
    post 60: (result >= 0) & (result <= len(s))
    modifies: -
    example: Length("abc") = 3
*)
procedure Length*(s: array of char): integer;
  var result: integer;
begin
  result := 0;
  (*@ invariant -: в s[0 .. result - 1] нет 0X
      variant: len(s) - result
  *)
  while (result < len(s)) & (s[result] # 0X) do inc(result) end;
  assert((result >= 0) & (result <= len(s)), 60);
  return result
end Length;

(*@ purpose: Сдвинуть хвост dst с позиции pos на n знаков вправо (что не помещается,
      отбрасывается) и записать 0X после него.
    modifies: dst
    example: Shift(3, 2, "abcdef") -- dst = "abc??def"
*)
procedure Shift(pos, n: integer; var dst: array of char);
  var i: integer;
begin
  i := Length(dst) - pos;
  if pos + n + i > len(dst) - 1 then i := len(dst) - pos - n - 1 end;
  dst[pos + n + i] := 0X;
  (*@ invariant -: dst[pos + n + i + 1 ..] -- сдвинутый хвост
      variant: i + 1
  *)
  while i >= 0 do
    dst[pos + n + i] := dst[pos + i]; dec(i)
  end
end Shift;

(*@ purpose: Вставить src в dst с позиции pos; не помещающиеся знаки отбрасываются.
    modifies: dst
    example: dst = "ad"; Insert("bc", 1, dst) -- dst = "abcd"
*)
procedure Insert*(src: array of char; pos: integer; var dst: array of char);
  var i, n: integer;
begin
  n := Length(src);
  if pos + n >= len(dst) - 1 then dst[len(dst) - 1] := 0X else Shift(pos, n, dst) end;
  i := 0;
  (*@ invariant -: src[0 .. i - 1] записаны в dst с позиции pos
      variant: len(dst) - pos - i
  *)
  while (src[i] # 0X) & (pos + i < len(dst) - 1) do
    dst[pos + i] := src[i]; inc(i)
  end
end Insert;

(*@ purpose: Дописать src в конец dst; не помещающиеся знаки отбрасываются.
    modifies: dst
    example: dst = "ab"; Append("c", dst) -- dst = "abc"
*)
procedure Append*(src: array of char; var dst: array of char);
begin
  Insert(src, Length(dst), dst)
end Append;

(*@ purpose: Удалить из src n знаков с позиции pos (до конца строки, если их меньше).
    modifies: src
    example: src = "abcd"; Delete(src, 1, 2) -- src = "ad"
*)
procedure Delete*(var src: array of char; pos, n: integer);
  var i: integer;
begin
  if pos + n >= Length(src) then src[pos] := 0X
  else
    i := 0;
    (*@ invariant -: src[pos .. pos + i - 1] -- знаки, следовавшие за удалёнными
        variant: len(src) - pos - n - i
    *)
    while src[pos + n + i] # 0X do
      src[pos + i] := src[pos + n + i]; inc(i)
    end;
    src[pos + i] := 0X
  end
end Delete;

(*@ purpose: Заменить в dst с позиции pos столько знаков, сколько их в src, на src.
    modifies: dst
    example: dst = "abcd"; Replace("XY", 1, dst) -- dst = "aXYd"
*)
procedure Replace*(src: array of char; pos: integer; var dst: array of char);
begin
  Delete(dst, pos, Length(src));
  Insert(src, pos, dst)
end Replace;

(*@ purpose: Записать в dst не более n знаков src с позиции pos; не помещающиеся отбрасываются.
    modifies: dst
    example: Extract("abcd", 1, 2, dst) -- dst = "bc"
*)
procedure Extract*(src: array of char; pos, n: integer; var dst: array of char);
  var i: integer;
begin
  i := 0;
  (*@ invariant -: dst[0 .. i - 1] = src[pos .. pos + i - 1]
      variant: n - i
  *)
  while (src[pos + i] # 0X) & (i < n) & (i < len(dst) - 1) do
    dst[i] := src[pos + i]; inc(i)
  end;
  dst[i] := 0X
end Extract;

(*@ purpose: Первая позиция не меньше pos, с которой в text входит pat, или -1.
    modifies: -
    example: Pos("cd", "abcdcd", 0) = 2; Pos("x", "ab", 0) = -1
*)
procedure Pos*(pat, text: array of char; pos: integer): integer;
  var result, i, j: integer;
begin
  result := -2; i := pos;
  (*@ invariant -: pat не входит в text с позиций pos .. i - 1
      variant: len(text) - i
  *)
  while result = -2 do
    j := 0;
    (*@ invariant -: pat[0 .. j - 1] = text[i .. i + j - 1]
        variant: len(pat) - j
    *)
    while (pat[j] = text[i + j]) & (pat[j] # 0X) do inc(j) end;
    if pat[j] = 0X then result := i
    elsif text[i + j] = 0X then result := -1
    else inc(i)
    end
  end;
  return result
end Pos;

(*@ purpose: Заменить в src строчные латинские буквы заглавными.
    modifies: src
    example: src = "ab1"; Cap(src) -- src = "AB1"
*)
procedure Cap*(var src: array of char);
  var i: integer;
begin
  i := 0;
  (*@ invariant -: src[0 .. i - 1] переведены в заглавные
      variant: len(src) - i
  *)
  while src[i] # 0X do src[i] := cap(src[i]); inc(i) end
end Cap;

(*@ purpose: Сравнение строк s и t: разность первых различных знаков (0 -- строки равны).
    modifies: -
    example: Compare("ab", "ac") < 0; Compare("ab", "ab") = 0
*)
procedure Compare*(s, t: array of char): integer;
  var result, i: integer;
begin
  i := 0;
  (*@ invariant -: s[0 .. i - 1] = t[0 .. i - 1], без 0X
      variant: len(s) - i
  *)
  while (i < len(s)) & (i < len(t)) & (s[i] # 0X) & (s[i] = t[i]) do inc(i) end;
  result := ord(s[i]) - ord(t[i]);
  return result
end Compare;

end Strings.
