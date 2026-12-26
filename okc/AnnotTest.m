(*@ module: AnnotTest
    kind: test
    purpose: Тесты контракта Annot.
*)
module AnnotTest;

import Annot, Diag, Out, Strings;

var
  d: Diag.List;
  a: Annot.Annotation;
  s: array 4096 of char;
  i: integer;

(*@ purpose: Разобрать text с новым списком диагностик;
      знак ` заменяется на 0AX, знак ~ на 9X.
    modifies: state
*)
procedure Parse(text: array of char);
  var j: integer;
begin
  for j := 0 to len(text) - 1 do
    if text[j] = "`" then text[j] := 0AX elsif text[j] = "~" then text[j] := 9X end
  end;
  d := Diag.New();
  a := Annot.Parse(text, 10, 7, d)
end Parse;

(*@ purpose: Разобрать склейку t1 и t2 (для длинных текстов).
    modifies: state
*)
procedure Parse2(t1, t2: array of char);
  var buf: array 512 of char;
begin
  copy(t1, buf);
  Strings.Append(t2, buf);
  Parse(buf)
end Parse2;

(*@ purpose: Проверить вид, код и текст клаузы номер k.
    modifies: -
*)
procedure Clause(k, kind, code: integer; text: array of char);
  var got: array 4096 of char;
begin
  assert(k < Annot.Count(a));
  assert(Annot.Kind(a, k) = kind);
  assert(Annot.Code(a, k) = code);
  Annot.GetText(a, k, got);
  assert(got = text);
  assert(Annot.TextLength(a, k) = Strings.Length(text))
end Clause;

(*@ purpose: Проверить, что разбор text дал ровно n ошибок и k клауз.
    modifies: state
*)
procedure Check(text: array of char; k, n: integer);
begin
  Parse(text);
  assert(Annot.Count(a) = k);
  assert(Diag.Errors(d) = n)
end Check;

(*@ purpose: Разобрать text и проверить, что первая ошибка имеет текст msg.
    modifies: state
*)
procedure ErrorWith(text, msg: array of char);
  var m: array Diag.MaxText of char;
begin
  Parse(text);
  assert(Diag.Errors(d) >= 1);
  Diag.GetText(d, 0, m);
  assert(m = msg)
end ErrorWith;

begin
  (* заголовок модуля: позиции и сжатые пробелы *)
  Parse(" module: IntStack`    kind: adt`    purpose: Stack  of~~ints.`    invariant 100: Valid`");
  assert(Diag.Errors(d) = 0);
  assert(Annot.Count(a) = 4);
  Clause(0, Annot.KModule, Annot.NoCode, "IntStack");
  Clause(1, Annot.KKind, Annot.NoCode, "adt");
  Clause(2, Annot.KPurpose, Annot.NoCode, "Stack of ints.");
  Clause(3, Annot.KInvariant, 100, "Valid");
  assert((Annot.Line(a, 0) = 10) & (Annot.Col(a, 0) = 8));
  assert((Annot.Line(a, 1) = 11) & (Annot.Col(a, 1) = 5));
  assert((Annot.Line(a, 3) = 13) & (Annot.Col(a, 3) = 5));
  assert(Annot.TextLength(a, 2) = 14);

  (* контракт процедуры: коды, черта, продолжение строк *)
  Parse2(" purpose: Put x.`    pre 20: a >= 0`      & b >= 0`    pre 21: s # nil`",
    "    post -: text`    modifies: s^");
  assert(Diag.Errors(d) = 0);
  assert(Annot.Count(a) = 5);
  Clause(1, Annot.KPre, 20, "a >= 0 & b >= 0");
  Clause(2, Annot.KPre, 21, "s # nil");
  Clause(3, Annot.KPost, Annot.Dash, "text");
  Clause(4, Annot.KModifies, Annot.NoCode, "s^");

  (* имя у old; пробелы перед двоеточием; табуляция как пробел *)
  Parse(" old oldSize: Size(s)`~old x : 1`pre 20 : y");
  assert(Diag.Errors(d) = 0);
  Clause(0, Annot.KOld, Annot.NoCode, "Size(s)");
  Annot.GetName(a, 0, s);
  assert(s = "oldSize");
  Annot.GetName(a, 1, s);
  assert(s = "x");
  Clause(2, Annot.KPre, 20, "y");
  Annot.GetName(a, 2, s);
  assert(s = "");

  (* двоеточия и слова-ключи внутри текста *)
  Parse(" example: Push(s, 7) on empty s: Size(s) = 1`  and note that pre is fine");
  assert(Diag.Errors(d) = 0);
  assert(Annot.Count(a) = 1);
  Clause(0, Annot.KExample, Annot.NoCode,
    "Push(s, 7) on empty s: Size(s) = 1 and note that pre is fine");

  (* форма цикла *)
  Parse(" invariant -: x >= 0; y >= 0`variant: y`");
  assert(Diag.Errors(d) = 0);
  Clause(0, Annot.KInvariant, Annot.Dash, "x >= 0; y >= 0");
  Clause(1, Annot.KVariant, Annot.NoCode, "y");

  (* все ключи *)
  Parse2("module: a`kind: a`purpose: a`invariant 1: a`pre 1: a`post 1: a`",
    "old n: a`modifies: a`example: a`variant: a`note: a`symbol: a`interrupt: a`path: a");
  assert(Diag.Errors(d) = 0);
  for i := 0 to Annot.MaxKind - 1 do assert(Annot.Kind(a, i) = i + 1) end;

  (* Find *)
  Parse(" kind: a`pre 20: x`pre 21: y`post 60: z");
  assert(Annot.Find(a, Annot.KPre, 0) = 1);
  assert(Annot.Find(a, Annot.KPre, 2) = 2);
  assert(Annot.Find(a, Annot.KPre, 3) = -1);
  assert(Annot.Find(a, Annot.KOld, 0) = -1);
  assert(Annot.Find(a, Annot.KPost, 0) = 3);

  (* кириллица как байты текста *)
  Parse(" purpose: Разбор  текста.");
  Clause(0, Annot.KPurpose, Annot.NoCode, "Разбор текста.");

  (* пустая аннотация *)
  Check("", 0, 1);
  Check(" `  ~ ", 0, 1);

  (* первая строка не клауза *)
  Check(" hello world", 0, 1);
  Check(" prefix: x", 0, 1);
  Parse(" hello`kind: a");
  assert(Annot.Count(a) = 1);
  assert(Diag.Errors(d) = 1);
  assert((Diag.Line(d, 0) = 10) & (Diag.Col(d, 0) = 8));

  (* ошибки в заголовке клаузы: клауза сохраняется, ошибка одна *)
  Parse("`  pre: x");
  assert(Annot.Count(a) = 1);
  assert(Diag.Errors(d) = 1);
  assert((Diag.Line(d, 0) = 11) & (Diag.Col(d, 0) = 3));
  Check(" post: x", 1, 1);
  Check(" invariant: x", 1, 1);
  Check(" old: x", 1, 1);
  Check(" module 5: M", 1, 1);
  Check(" kind -: M", 1, 1);
  Check(" purpose x: M", 1, 1);
  Check(" old 5: x", 1, 1);
  Check(" pre x: y", 1, 1);

  (* пустой текст клаузы *)
  Check(" pre 20:", 1, 1);
  Check(" purpose:`  ", 1, 1);
  Check(" pre 20:`post 60: x", 2, 1);

  (* границы кода и имени *)
  Parse(" pre 999999: x");
  assert(Diag.Errors(d) = 0);
  Clause(0, Annot.KPre, Annot.MaxCode, "x");
  Parse(" pre 0: x");
  Clause(0, Annot.KPre, 0, "x");
  Check(" pre 1000000: x", 1, 1);
  Check(" pre 99999999999999999999: x", 1, 1);
  Parse(" old abcdefghijklmnopqrstuvwxyzabcde: x");
  assert(Diag.Errors(d) = 0);
  Check(" old abcdefghijklmnopqrstuvwxyzabcdef: x", 1, 1);

  (* переполнение числа клауз *)
  d := Diag.New();
  for i := 0 to Annot.MaxClauses do
    s[8 * i] := "n"; s[8 * i + 1] := "o"; s[8 * i + 2] := "t"; s[8 * i + 3] := "e";
    s[8 * i + 4] := ":"; s[8 * i + 5] := "x"; s[8 * i + 6] := 0AX; s[8 * i + 7] := " "
  end;
  s[8 * (Annot.MaxClauses + 1)] := 0X;
  a := Annot.Parse(s, 1, 1, d);
  assert(Annot.Count(a) = Annot.MaxClauses);
  assert(Diag.Errors(d) = 1);
  for i := 0 to Annot.MaxClauses - 1 do assert(Annot.Kind(a, i) = Annot.KNote) end;

  (* последняя клауза без перевода строки и с переводом *)
  Check(" kind: a", 1, 0);
  Check(" kind: a`", 1, 0);
  Check("kind: a`kind: b`", 2, 0);


  (* текст каждой ошибки разбора аннотации *)
  ErrorWith(" ", "empty annotation");
  ErrorWith(" just words", "clause expected");
  ErrorWith(" purpose:", "clause text expected");
  ErrorWith(" pre: x > 0", "code or - expected");
  ErrorWith(" pre 1000000: x > 0", "code too large");
  ErrorWith(" old: x", "name expected");
  ErrorWith(" old aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa: x", "name too long");
  ErrorWith(" purpose 5: x", "unexpected code or name");
  s[0] := 0X;
  for i := 0 to Annot.MaxClauses do Strings.Append(" note: x`", s) end;
  ErrorWith(s, "too many clauses");
  Out.String("AnnotTest: OK"); Out.Ln
end AnnotTest.
