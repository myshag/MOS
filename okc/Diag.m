(*@ module: Diag
    kind: adt
    purpose: Накопление диагностик компилятора с позициями в исходном тексте.
    invariant 100: Valid
*)
module Diag;

import Strings;

const
  MaxCount* = 100;  (* сколько записей хранится; остальные только учитываются в счётчиках *)
  MaxText* = 120;   (* размер буфера текста записи, включая завершающий 0X *)
  Error* = 0;       (* ошибка: программа не соответствует языку или правилам *)
  Warning* = 1;     (* предупреждение: сомнительное, но допустимое место *)

type
  List* = pointer to ListDesc;
  Entry = record
    sev, line, col: integer;
    text: array MaxText of char       (* строка с 0X *)
  end;
  ListDesc = record
    n: integer;                       (* хранимые записи: items[0..n) *)
    total: integer;                   (* добавлено всего, включая не сохранённые *)
    errors: integer;                  (* из них с sev = Error *)
    items: array MaxCount of Entry
  end;

(*@ purpose: Инвариант типа: счётчики согласованы, хранятся первые MaxCount записей.
    modifies: -
*)
procedure Valid(d: List): boolean;
begin
  return (d # nil) & (d.n >= 0) & (d.n <= MaxCount) & (d.n <= d.total)
    & (d.errors >= 0) & (d.errors <= d.total)
    & ((d.n = d.total) or (d.n = MaxCount))
end Valid;

(*@ purpose: Число хранимых записей.
    pre 20: d # nil
    post 60: (result >= 0) & (result <= MaxCount)
    modifies: -
    example: Count(New()) = 0
*)
procedure Count*(d: List): integer;
  var result: integer;
begin
  assert(d # nil, 20);
  result := d.n;
  assert((result >= 0) & (result <= MaxCount), 60);
  return result
end Count;

(*@ purpose: Число добавленных записей, включая не сохранённые из-за переполнения.
    pre 20: d # nil
    post 60: result >= Count(d)
    modifies: -
    example: после MaxCount + 5 вызовов Add на новом списке: Total(d) = MaxCount + 5
*)
procedure Total*(d: List): integer;
  var result: integer;
begin
  assert(d # nil, 20);
  result := d.total;
  assert(result >= Count(d), 60);
  return result
end Total;

(*@ purpose: Число добавленных записей с серьёзностью Error.
    pre 20: d # nil
    post 60: (result >= 0) & (result <= Total(d))
    modifies: -
    example: после Add(d, Warning, ...) на новом списке: Errors(d) = 0
*)
procedure Errors*(d: List): integer;
  var result: integer;
begin
  assert(d # nil, 20);
  result := d.errors;
  assert((result >= 0) & (result <= Total(d)), 60);
  return result
end Errors;

(*@ purpose: Серьёзность записи номер i.
    pre 20: d # nil
    pre 21: (i >= 0) & (i < Count(d))
    post 60: (result = Error) or (result = Warning)
    modifies: -
    example: после Add(d, Warning, 1, 1, "w") на новом списке: Severity(d, 0) = Warning
*)
procedure Severity*(d: List; i: integer): integer;
  var result: integer;
begin
  assert(d # nil, 20);
  assert((i >= 0) & (i < Count(d)), 21);
  result := d.items[i].sev;
  assert((result = Error) or (result = Warning), 60);
  return result
end Severity;

(*@ purpose: Строка исходного текста записи номер i (с 1).
    pre 20: d # nil
    pre 21: (i >= 0) & (i < Count(d))
    post 60: result >= 1
    modifies: -
    example: после Add(d, Error, 3, 5, "x") на новом списке: Line(d, 0) = 3
*)
procedure Line*(d: List; i: integer): integer;
  var result: integer;
begin
  assert(d # nil, 20);
  assert((i >= 0) & (i < Count(d)), 21);
  result := d.items[i].line;
  assert(result >= 1, 60);
  return result
end Line;

(*@ purpose: Столбец исходного текста записи номер i (с 1, в байтах).
    pre 20: d # nil
    pre 21: (i >= 0) & (i < Count(d))
    post 60: result >= 1
    modifies: -
    example: после Add(d, Error, 3, 5, "x") на новом списке: Col(d, 0) = 5
*)
procedure Col*(d: List; i: integer): integer;
  var result: integer;
begin
  assert(d # nil, 20);
  assert((i >= 0) & (i < Count(d)), 21);
  result := d.items[i].col;
  assert(result >= 1, 60);
  return result
end Col;

(*@ purpose: Скопировать текст записи номер i в s.
    pre 20: d # nil
    pre 21: (i >= 0) & (i < Count(d))
    pre 22: len(s) >= MaxText
    post 60: Strings.Length(s) < MaxText
    post -: s -- сохранённый текст записи, завершённый 0X
    modifies: s
    example: после Add(d, Error, 3, 5, "x") на новом списке: GetText(d, 0, s) даёт s = "x"
*)
procedure GetText*(d: List; i: integer; var s: array of char);
begin
  assert(d # nil, 20);
  assert((i >= 0) & (i < Count(d)), 21);
  assert(len(s) >= MaxText, 22);
  copy(d.items[i].text, s);
  assert(Strings.Length(s) < MaxText, 60)
end GetText;

(*@ purpose: Создать пустой список.
    post 60: result # nil
    post 61: (Count(result) = 0) & (Total(result) = 0) & (Errors(result) = 0)
    modifies: -
    example: Total(New()) = 0
*)
procedure New*(): List;
  var result: List;
begin
  new(result);
  result.n := 0; result.total := 0; result.errors := 0;
  assert(result # nil, 60);
  assert((Count(result) = 0) & (Total(result) = 0) & (Errors(result) = 0), 61);
  assert(Valid(result), 100);
  return result
end New;

(*@ purpose: Добавить запись. Если хранилище заполнено, запись только учитывается в счётчиках.
    pre 20: d # nil
    pre 21: (sev = Error) or (sev = Warning)
    pre 22: line >= 1
    pre 23: col >= 1
    pre 24: Total(d) < max(integer)
    old oldCount: Count(d)
    old oldTotal: Total(d)
    old oldErrors: Errors(d)
    post 60: Total(d) = oldTotal + 1
    post 61: (sev = Error) & (Errors(d) = oldErrors + 1)
      or (sev = Warning) & (Errors(d) = oldErrors)
    post 62: (oldCount < MaxCount) & (Count(d) = oldCount + 1)
      or (oldCount = MaxCount) & (Count(d) = MaxCount)
    post 63: (oldCount = MaxCount)
      or (Severity(d, oldCount) = sev) & (Line(d, oldCount) = line) & (Col(d, oldCount) = col)
    post -: сохранённый текст -- начало text до первого 0X, не длиннее MaxText - 1 знаков
    modifies: d^
    example: Add(d, Error, 3, 5, "x") на новом d: Count(d) = 1, Errors(d) = 1, Line(d, 0) = 3
*)
procedure Add*(d: List; sev, line, col: integer; text: array of char);
  var oldCount, oldTotal, oldErrors, j: integer;
begin
  assert(d # nil, 20);
  assert((sev = Error) or (sev = Warning), 21);
  assert(line >= 1, 22);
  assert(col >= 1, 23);
  assert(Total(d) < max(integer), 24);
  oldCount := Count(d);
  oldTotal := Total(d);
  oldErrors := Errors(d);
  if d.n < MaxCount then
    d.items[d.n].sev := sev; d.items[d.n].line := line; d.items[d.n].col := col;
    j := 0;
    (*@ invariant -: text[0..j) скопирован в начало буфера записи
        variant: MaxText - 1 - j
    *)
    while (j < len(text)) & (j < MaxText - 1) & (text[j] # 0X) do
      d.items[d.n].text[j] := text[j]; inc(j)
    end;
    d.items[d.n].text[j] := 0X;
    inc(d.n)
  end;
  inc(d.total);
  if sev = Error then inc(d.errors) end;
  assert(Total(d) = oldTotal + 1, 60);
  assert((sev = Error) & (Errors(d) = oldErrors + 1)
    or (sev = Warning) & (Errors(d) = oldErrors), 61);
  assert((oldCount < MaxCount) & (Count(d) = oldCount + 1)
    or (oldCount = MaxCount) & (Count(d) = MaxCount), 62);
  assert((oldCount = MaxCount)
    or (Severity(d, oldCount) = sev) & (Line(d, oldCount) = line) & (Col(d, oldCount) = col), 63);
  assert(Valid(d), 100)
end Add;

end Diag.
