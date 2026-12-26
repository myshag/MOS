(*@ module: ScanTest
    kind: test
    purpose: Тесты контракта Scan.
*)
module ScanTest;

import Diag, Out, Scan, Strings;

var
  d: Diag.List;
  sc: Scan.Scanner;
  k, i, prev: integer;
  big: array 5000 of char;

(*@ purpose: Начать разбор text с новым списком диагностик; знак ` в text заменяется на 0AX.
    modifies: state
*)
procedure Start(text: array of char);
  var j: integer;
begin
  for j := 0 to len(text) - 1 do
    if text[j] = "`" then text[j] := 0AX end
  end;
  d := Diag.New();
  sc := Scan.New(text, d)
end Start;

(*@ purpose: Проверить вид текущей лексемы и перейти к следующей, если это не конец.
    modifies: state
*)
procedure Expect(kind: integer);
begin
  assert(Scan.Kind(sc) = kind);
  if kind # Scan.Eof then Scan.Next(sc, d) end
end Expect;

(*@ purpose: Проверить вид и текст текущей лексемы и перейти к следующей.
    modifies: state
*)
procedure ExpectLex(kind: integer; lex: array of char);
  var t: array 64 of char;
begin
  assert(Scan.Kind(sc) = kind);
  Scan.GetLexeme(sc, t);
  assert(t = lex);
  assert(Scan.LexemeLength(sc) = Strings.Length(lex));
  Scan.Next(sc, d)
end ExpectLex;

(*@ purpose: Проверить лексему Int или Char с данным значением и перейти к следующей.
    modifies: state
*)
procedure ExpectVal(kind: integer; val: longint);
begin
  assert(Scan.Kind(sc) = kind);
  assert(Scan.IntValue(sc) = val);
  Scan.Next(sc, d)
end ExpectVal;

(*@ purpose: Проверить, что text даёт ошибочную лексему, ошибку в списке и затем конец.
    modifies: state
*)
procedure ExpectIllegal(text: array of char);
begin
  Start(text);
  assert(Scan.Kind(sc) = Scan.Illegal);
  assert(Diag.Errors(d) = 1);
  Scan.Next(sc, d);
  assert(Scan.Kind(sc) = Scan.Eof)
end ExpectIllegal;

(*@ purpose: Прочитать text до конца и проверить единственную ошибку с текстом msg.
    modifies: state
*)
procedure ErrorWith(text, msg: array of char);
  var m: array Diag.MaxText of char; guard: integer;
begin
  Start(text); guard := 0;
  (*@ invariant -: прочитано guard лексем
      variant: 100 - guard
  *)
  while (Scan.Kind(sc) # Scan.Eof) & (guard < 100) do Scan.Next(sc, d); inc(guard) end;
  assert(Diag.Errors(d) = 1);
  Diag.GetText(d, 0, m);
  assert(m = msg)
end ErrorWith;

(*@ purpose: Заполнить big текстом: prefix, затем n знаков c, затем suffix.
    modifies: big
*)
procedure Fill(prefix: array of char; c: char; n: integer; suffix: array of char);
  var j: integer;
begin
  copy(prefix, big);
  j := Strings.Length(big);
  (*@ invariant -: big[0..j) -- prefix и уже записанные знаки c
      variant: n
  *)
  while n > 0 do big[j] := c; inc(j); dec(n) end;
  big[j] := 0X;
  Strings.Append(suffix, big)
end Fill;

begin
  (* пустой текст *)
  Start("");
  assert(Scan.Kind(sc) = Scan.Eof);
  assert(Scan.Size(sc) = 0);
  assert(Scan.Offset(sc) = 0);
  assert(Scan.LexemeLength(sc) = 0);
  assert(Diag.Errors(d) = 0);

  (* только пробельные знаки *)
  Start("  `	`  ");
  Expect(Scan.Eof);
  assert(Scan.Offset(sc) = Scan.Size(sc));

  (* простой модуль *)
  Start("module M; end M.");
  ExpectLex(Scan.KwModule, "module");
  ExpectLex(Scan.Ident, "M");
  Expect(Scan.Semicolon);
  Expect(Scan.KwEnd);
  ExpectLex(Scan.Ident, "M");
  Expect(Scan.Dot);
  Expect(Scan.Eof);
  assert(Diag.Errors(d) = 0);

  (* операции и разделители *)
  Start("+ - * / ~ & . , ; | ( ) [ ] { } := ^ = # < <= > >= .. :");
  for k := Scan.Plus to Scan.Colon do Expect(k) end;
  Expect(Scan.Eof);

  (* слитное написание *)
  Start("a:=b[i]^.f(x)<=y..z");
  Expect(Scan.Ident); Expect(Scan.Becomes); Expect(Scan.Ident); Expect(Scan.LBrack);
  Expect(Scan.Ident); Expect(Scan.RBrack); Expect(Scan.Caret); Expect(Scan.Dot);
  Expect(Scan.Ident); Expect(Scan.LParen); Expect(Scan.Ident); Expect(Scan.RParen);
  Expect(Scan.Leq); Expect(Scan.Ident); Expect(Scan.Upto); Expect(Scan.Ident);
  Expect(Scan.Eof);
  Start("a->b - >c");
  Expect(Scan.Ident); Expect(Scan.Arrow); Expect(Scan.Ident); Expect(Scan.Minus);
  Expect(Scan.Gtr); Expect(Scan.Ident); Expect(Scan.Eof);

  (* все ключевые слова по порядку кодов *)
  Start("array begin by case const div do else elsif end exit for if import in is loop mod");
  for k := Scan.KwArray to Scan.KwMod do Expect(k) end;
  Expect(Scan.Eof);
  Start("module nil of or pointer procedure record repeat return then to type until var");
  for k := Scan.KwModule to Scan.KwVar do Expect(k) end;
  Expect(Scan.Eof);
  Start("while with");
  Expect(Scan.KwWhile); Expect(Scan.KwWith); Expect(Scan.Eof);

  (* похожие на ключевые слова идентификаторы *)
  Start("ARRAY Module beginx END true x1 _");
  ExpectLex(Scan.Ident, "ARRAY");
  ExpectLex(Scan.Ident, "Module");
  ExpectLex(Scan.Ident, "beginx");
  ExpectLex(Scan.Ident, "END");
  ExpectLex(Scan.Ident, "true");
  ExpectLex(Scan.Ident, "x1");
  assert(Scan.Kind(sc) = Scan.Illegal);

  (* числа *)
  Start("0 123 0FFH 41X 0AX 2147483648 9223372036854775807");
  ExpectVal(Scan.Int, 0);
  ExpectVal(Scan.Int, 123);
  ExpectVal(Scan.Int, 255);
  ExpectVal(Scan.Char, 65);
  ExpectVal(Scan.Char, 10);
  ExpectVal(Scan.Int, 2147483648);
  ExpectVal(Scan.Int, max(longint));
  Expect(Scan.Eof);
  assert(Diag.Errors(d) = 0);
  Start("1.5 1.5E3 2.0D-2 1.E+1 1.");
  ExpectLex(Scan.Real, "1.5");
  ExpectLex(Scan.Real, "1.5E3");
  ExpectLex(Scan.Real, "2.0D-2");
  ExpectLex(Scan.Real, "1.E+1");
  ExpectLex(Scan.Real, "1.");
  Expect(Scan.Eof);

  (* диапазон: точка после числа не делает его вещественным *)
  Start("1..5");
  ExpectVal(Scan.Int, 1);
  Expect(Scan.Upto);
  ExpectVal(Scan.Int, 5);
  Expect(Scan.Eof);

  (* строки *)
  Start("'abc'");
  ExpectLex(Scan.String, "abc");
  Expect(Scan.Eof);
  Start('"x y"');
  ExpectLex(Scan.String, "x y");
  Start("''");
  ExpectLex(Scan.String, "");
  Start("'(* not a comment *)'");
  ExpectLex(Scan.String, "(* not a comment *)");

  (* комментарии и аннотации *)
  Start("(* a (* b *) c *) X");
  ExpectLex(Scan.Ident, "X");
  Expect(Scan.Eof);
  Start("(*@ pre 20: x *)Y");
  ExpectLex(Scan.Annotation, " pre 20: x ");
  ExpectLex(Scan.Ident, "Y");
  Start("(*@ a (* b *) c *)");
  ExpectLex(Scan.Annotation, " a (* b *) c ");
  Expect(Scan.Eof);
  Start("(* x *)(*@*)");
  ExpectLex(Scan.Annotation, "");
  Expect(Scan.Eof);
  Start("(**)");
  Expect(Scan.Eof);
  assert(Diag.Errors(d) = 0);

  (* позиции *)
  Start("a`  b");
  assert((Scan.Line(sc) = 1) & (Scan.Col(sc) = 1) & (Scan.Offset(sc) = 0));
  Scan.Next(sc, d);
  assert((Scan.Line(sc) = 2) & (Scan.Col(sc) = 3) & (Scan.Offset(sc) = 4));
  Start("(* `` *) x");
  assert((Scan.Line(sc) = 3) & (Scan.Col(sc) = 5));

  (* смещения строго растут, у Eof смещение равно длине текста *)
  Start("procedure P*(var a: array of char); begin a[0] := 0X end P;");
  prev := -1;
  (*@ invariant -: prev -- смещение предыдущей лексемы
      variant: Scan.Size(sc) - prev
  *)
  while Scan.Kind(sc) # Scan.Eof do
    assert(Scan.Offset(sc) > prev);
    prev := Scan.Offset(sc);
    Scan.Next(sc, d)
  end;
  assert(Scan.Offset(sc) = Scan.Size(sc));
  assert(Diag.Errors(d) = 0);

  (* ошибки *)
  ExpectIllegal("$");
  ExpectIllegal("'abc");
  ExpectIllegal("'ab`c'");
  ExpectIllegal("99999999999999999999");
  Start("8000000000000000H 0FFFFFFFFFFFFFFFFH 7FFFFFFFFFFFFFFFH 0FFFFFFFFH");
  ExpectVal(Scan.Int, min(longint)); ExpectVal(Scan.Int, -1);
  ExpectVal(Scan.Int, max(longint)); ExpectVal(Scan.Int, 4294967295);
  assert(Diag.Errors(d) = 0);
  ExpectIllegal("10000000000000000H");
  ExpectIllegal("0FFFFFFFFFFFFFFFFX");
  ExpectIllegal("0FF");
  ExpectIllegal("100X");
  big[0] := chr(200); big[1] := 0X;
  ExpectIllegal(big);

  (* незакрытый комментарий: ошибка и конец текста *)
  Start("x (* abc");
  Expect(Scan.Ident);
  assert(Scan.Kind(sc) = Scan.Eof);
  assert(Diag.Errors(d) = 1);

  (* после ошибочной лексемы разбор продолжается *)
  Start("a $ b");
  Expect(Scan.Ident);
  Expect(Scan.Illegal);
  Expect(Scan.Ident);
  Expect(Scan.Eof);
  assert(Diag.Errors(d) = 1);

  (* слишком длинный идентификатор *)
  for i := 0 to len(big) - 2 do big[i] := "a" end;
  big[len(big) - 1] := 0X;
  ExpectIllegal(big);


  (* текст каждой ошибки сканера *)
  ErrorWith("$", "illegal character");
  ErrorWith("'abc", "string not terminated");
  ErrorWith("'ab`c'", "line break in string");
  ErrorWith("99999999999999999999", "number too large");
  ErrorWith("100X", "character code too large");
  ErrorWith("1A.5", "hexadecimal digit in real number");
  ErrorWith("1.5E", "digit expected in exponent");
  ErrorWith("(* abc", "comment not terminated");
  ErrorWith("(*@ abc", "annotation not terminated");
  Fill("", "1", 4500, ""); ErrorWith(big, "number too long");
  Fill("", "a", 4500, ""); ErrorWith(big, "identifier too long");
  Fill('"', "a", 4500, '"'); ErrorWith(big, "string too long");
  Fill("(*@ ", "a", 4500, " *)"); ErrorWith(big, "annotation too long");
  Out.String("ScanTest: OK"); Out.Ln
end ScanTest.
