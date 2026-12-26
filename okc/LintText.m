(*@ module: LintText
    kind: lib
    purpose: Проверка правил по тексту модуля: S-1 (строки), S-3 и L-20.
    note: S-1: не более 1000 строк кода и не более 2000 строк файла; строка кода -- непустая
      строка, где есть знаки вне комментариев. S-3: строка не длиннее 100 знаков, знаком
      считается символ Юникода в UTF-8. L-20: внутри комментария нет открывающей скобки
      комментария. Строковые литералы вне комментариев скобок не открывают. Последняя строка
      без перевода строки проверяется так же; CR перед LF знаком строки не считается. Столбец
      L-20 -- в байтах, как у остальных диагностик.
*)
module LintText;

import Diag;

const
  MaxLineChars = 100;
  MaxFileLines = 2000;
  MaxCodeLines = 1000;

type
  State = record
    line, chars, depth: integer;     (* номер строки, знаков в ней, вложенность комментариев *)
    bytes: integer;                  (* байтов в строке (столбец для диагностик) *)
    fileLines, codeLines: integer;   (* законченные строки: всего и с кодом *)
    quote: char;                     (* закрывающий знак открытого литерала или 0X *)
    hasCode: boolean                 (* в текущей строке есть знаки вне комментариев *)
  end;

(*@ purpose: Проверить, что байт c начинает символ UTF-8 (а не продолжает его).
    modifies: -
    example: IsStart("a") -- true
*)
procedure IsStart(c: char): boolean;
begin
  return (c < 80X) or (c >= 0C0X)
end IsStart;

(*@ purpose: Закончить строку s.line: учесть её в счётчиках и проверить S-1 и S-3.
    pre 20: d # nil
    modifies: s, d^
    example: после 801-й строки добавляется ошибка S-1
*)
procedure EndLine(var s: State; d: Diag.List);
begin
  assert(d # nil, 20);
  inc(s.fileLines);
  if s.hasCode then inc(s.codeLines) end;
  if s.chars > MaxLineChars then
    Diag.Add(d, Diag.Error, s.line, MaxLineChars + 1, "S-3: line is longer than 100 characters")
  end;
  if s.fileLines = MaxFileLines + 1 then
    Diag.Add(d, Diag.Error, s.line, 1, "S-1: file is longer than 2000 lines")
  end;
  if s.hasCode & (s.codeLines = MaxCodeLines + 1) then
    Diag.Add(d, Diag.Error, s.line, 1, "S-1: more than 1000 lines of code")
  end;
  inc(s.line); s.chars := 0; s.bytes := 0; s.hasCode := false; s.quote := 0X
end EndLine;

(*@ purpose: Учесть знак c вне комментария: открыть или закрыть литерал, отметить код.
    modifies: s
    example: знак " при закрытом литерале открывает литерал
*)
procedure Plain(c: char; var s: State);
begin
  if s.quote # 0X then
    if c = s.quote then s.quote := 0X end
  elsif (c = '"') or (c = "'") then
    s.quote := c
  end;
  if c > " " then s.hasCode := true end
end Plain;

(*@ purpose: Открыть комментарий в строке s.line; внутри комментария -- ошибка L-20.
    pre 20: d # nil
    modifies: s, d^
    example: вторая открывающая скобка подряд даёт ошибку L-20
*)
procedure OpenComment(var s: State; d: Diag.List);
begin
  assert(d # nil, 20);
  if s.depth > 0 then
    Diag.Add(d, Diag.Error, s.line, s.bytes, "L-20: comment bracket inside a comment")
  end;
  inc(s.depth)
end OpenComment;

(*@ purpose: Проверить знак text[i] и при необходимости следующий; вернуть число пропущенных
      знаков (0 или 1).
    pre 20: (d # nil) & (i >= 0) & (i < len(text))
    post 60: (result = 0) or (result = 1)
    modifies: s, d^
    example: для text[i] = "(" и text[i + 1] = "*" результат 1
*)
procedure Step(var text: array of char; i: integer; var s: State; d: Diag.List): integer;
  var result: integer; two: boolean;
begin
  assert((d # nil) & (i >= 0) & (i < len(text)), 20);
  result := 0;
  two := i + 1 < len(text);
  inc(s.bytes);
  if two & (text[i] = 0DX) & (text[i + 1] = 0AX) then (* CR перед LF -- часть конца строки *)
  elsif IsStart(text[i]) then inc(s.chars)
  end;
  if two & (text[i] = "(") & (text[i + 1] = "*") & (s.quote = 0X) then
    OpenComment(s, d); result := 1
  elsif two & (text[i] = "*") & (text[i + 1] = ")") & (s.depth > 0) then
    dec(s.depth); result := 1
  elsif s.depth = 0 then
    Plain(text[i], s)
  end;
  if result = 1 then inc(s.chars); inc(s.bytes) end;
  assert((result = 0) or (result = 1), 60);
  return result
end Step;

(*@ purpose: Проверить текст text по правилам S-1, S-3 и L-20; ошибки дописываются в d.
    pre 20: d # nil
    modifies: d^
    note: text -- var лишь чтобы не копировать большой текст на стек; не изменяется.
    example: строка из 101 знака даёт ошибку S-3
*)
procedure Check*(var text: array of char; d: Diag.List);
  var i: integer; s: State;
begin
  assert(d # nil, 20);
  s.line := 1; s.chars := 0; s.bytes := 0; s.depth := 0; s.fileLines := 0; s.codeLines := 0;
  s.quote := 0X; s.hasCode := false;
  i := 0;
  (*@ invariant -: обработаны знаки text[0..i)
      variant: len(text) - i
  *)
  while (i < len(text)) & (text[i] # 0X) do
    if text[i] = 0AX then EndLine(s, d)
    else i := i + Step(text, i, s, d)
    end;
    inc(i)
  end;
  if (s.chars > 0) or s.hasCode then EndLine(s, d) end (* последняя строка без перевода *)
end Check;

end LintText.
