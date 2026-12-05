(*@ module: LintTextTest
    kind: test
    purpose: Тесты контракта LintText.
*)
module LintTextTest;

import Diag, LintText, Out, Strings;

var
  d: Diag.List;
  src: array 40000 of char;
  msg: array Diag.MaxText of char;
  i: integer;
  row: array 1000 of char;

(*@ purpose: Проверить text (знак ` -- перевод строки); диагностики в d.
    modifies: state
*)
procedure Run(text: array of char);
begin
  copy(text, src);
  for i := 0 to Strings.Length(src) - 1 do
    if src[i] = "`" then src[i] := 0AX end
  end;
  d := Diag.New();
  LintText.Check(src, d)
end Run;

(*@ purpose: Проверить, что text чист.
    modifies: state
*)
procedure Clean(text: array of char);
begin
  Run(text);
  assert(Diag.Total(d) = 0)
end Clean;

(*@ purpose: Проверить ровно одну диагностику: начало rule, строка line, столбец col.
    modifies: state
*)
procedure Only(text, rule: array of char; line, col: integer);
  var pre: array 16 of char;
begin
  Run(text);
  assert(Diag.Total(d) = 1);
  Diag.GetText(d, 0, msg);
  Strings.Extract(msg, 0, Strings.Length(rule), pre);
  assert(pre = rule);
  assert((Diag.Line(d, 0) = line) & (Diag.Col(d, 0) = col))
end Only;

(*@ purpose: Построить в row строку: prefix, count знаков piece подряд, suffix и перевод строки.
    modifies: row
*)
procedure Row(prefix, piece: array of char; count: integer; suffix: array of char);
  var k: integer;
begin
  copy(prefix, row);
  for k := 1 to count do Strings.Append(piece, row) end;
  Strings.Append(suffix, row);
  Strings.Append("`", row)
end Row;

(*@ purpose: Построить в src count строк (код или комментарий) и проверить их.
    modifies: state
*)
procedure Lines(count: integer; comment: boolean);
  var k: integer;
begin
  src[0] := 0X;
  for k := 1 to count do
    if comment then Strings.Append("(* c *)", src) else Strings.Append("x := 1", src) end;
    Strings.Append("`", src)
  end;
  d := Diag.New();
  for k := 0 to Strings.Length(src) - 1 do
    if src[k] = "`" then src[k] := 0AX end
  end;
  LintText.Check(src, d)
end Lines;

begin
  Clean("module M; end M.");
  Clean("");

  (* S-3 *)
  Row("", "0", 100, ""); Clean(row);
  Row("", "0", 101, ""); Only(row, "S-3", 1, 101);
  Row("x`", "0", 101, ""); Only(row, "S-3", 2, 101);
  Row("(* ", "Ж", 94, " *)"); Clean(row);
  Row("(* ", "Ж", 95, " *)"); Only(row, "S-3", 1, 101);

  (* L-20 *)
  Clean("(* a *) x (* b *)");
  Only("(* a (* b *) c *)", "L-20", 1, 6);
  Only("(*@ a`b (* c *)`*)", "L-20", 2, 3);
  Clean('x := "(*"');
  Clean("y := '(*'");
  Clean("(* a *)`(* b *)");
  Only("(* Жук (* b *) *)", "L-20", 1, 11);

  (* последняя строка без перевода строки и CR перед LF *)
  Row("", "0", 101, ""); row[Strings.Length(row) - 1] := 0X; Only(row, "S-3", 1, 101);
  Row("", "0", 100, 0DX); Clean(row);
  Row("", "0", 101, 0DX); Only(row, "S-3", 1, 101);

  (* S-1 *)
  Lines(2000, false); assert(Diag.Total(d) = 1);
  Diag.GetText(d, 0, msg); assert(msg[0] = "S");
  Lines(1000, false); assert(Diag.Total(d) = 0);
  Lines(1001, false); assert(Diag.Total(d) = 1);
  Lines(2000, true); assert(Diag.Total(d) = 0);
  Lines(2001, true); assert(Diag.Total(d) = 1);

  Out.String("LintTextTest: OK"); Out.Ln
end LintTextTest.
