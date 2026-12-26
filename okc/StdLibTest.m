(*@ module: StdLibTest
    kind: test
    purpose: Тесты чистых стандартных модулей Strings, Bit, Conv. Проходят и с библиотекой obc,
      и с модулями std/*.m, собранными okc: так проверяется, что поведение совпадает.
    note: Вещественное число проверяется по разрядам: порядок e (x = m * 2^e, 1 <= m < 2) и
      53 разряда m тремя кусками по 17, 18 и 18. Бесконечность -- порядок 9999, ноль -- -9999.
      Эталоны посчитаны независимо (Python, float и struct).
*)
module StdLibTest;

import Bit, Conv, Out, Strings;

const
  Inf = 9999; Zero = -9999;

var
  bad: integer;

(*@ purpose: Учесть проверку ok с именем name.
    modifies: bad, io
*)
procedure Check(ok: boolean; name: array of char);
begin
  if ~ok then Out.String("failed: "); Out.String(name); Out.Ln; inc(bad) end
end Check;

(*@ purpose: Разложить |x| на порядок e и куски мантиссы c1, c2, c3.
    modifies: e, c1, c2, c3
*)
procedure Split(x: longreal; var e: integer; var c1, c2, c3: longint);
begin
  x := abs(x); e := 0; c1 := 0; c2 := 0; c3 := 0;
  if (x > 1.0D0) & (x * 0.5D0 = x) then e := Inf
  elsif x = 0.0D0 then e := Zero
  else
    (*@ invariant -: исходное x = x * 2^e
        variant: 0
    *)
    while x >= 2.0D0 do x := x * 0.5D0; inc(e) end;
    (*@ invariant -: исходное x = x * 2^e
        variant: 0
    *)
    while x < 1.0D0 do x := x * 2.0D0; dec(e) end;
    x := x * 131072.0D0; c1 := entier(x); x := (x - c1) * 262144.0D0;
    c2 := entier(x); x := (x - c2) * 262144.0D0; c3 := entier(x)
  end
end Split;

(*@ purpose: Проверить разложение y с эталоном.
    modifies: bad, io
*)
procedure Same(y: longreal; text: array of char; e, c1, c2, c3: integer);
  var f: integer; d1, d2, d3: longint;
begin
  Split(y, f, d1, d2, d3);
  if (f # e) or (d1 # c1) or (d2 # c2) or (d3 # c3) then
    Out.String("failed: '"); Out.String(text); Out.String("' -> ");
    Out.Int(f, 0); Out.Char(" "); Out.LongInt(d1, 0); Out.Char(" "); Out.LongInt(d2, 0);
    Out.Char(" "); Out.LongInt(d3, 0); Out.Ln; inc(bad)
  end
end Same;

(*@ purpose: Проверить Conv.LongRealVal(text) с эталоном.
    modifies: bad, io
*)
procedure R(text: array of char; e, c1, c2, c3: integer);
begin
  Same(Conv.LongRealVal(text), text, e, c1, c2, c3)
end R;

(*@ purpose: Проверить Conv.RealVal(text) с эталоном.
    modifies: bad, io
*)
procedure F(text: array of char; e, c1, c2: integer);
  var x: real;
begin
  x := Conv.RealVal(text);
  Same(x, text, e, c1, c2, 0)
end F;

(*@ purpose: Strings.
    modifies: bad, io
*)
procedure TestStrings;
  var s: array 8 of char; t: array 4 of char; full: array 3 of char;
begin
  full[0] := "a"; full[1] := "b"; full[2] := "c";
  Check(Strings.Length("abc") = 3, "Length");
  Check(Strings.Length(full) = 3, "Length without 0X");
  s := "ad"; Strings.Insert("bc", 1, s); Check(s = "abcd", "Insert");
  s := "abcdef"; Strings.Insert("XYZ", 2, s); (* как в obc: 0X в конце затирается *)
  Check((s[4] = "Z") & (s[6] = "d") & (s[7] = "e"), "Insert cut tail");
  s := "abc"; Strings.Insert("0123456789", 1, s); Check(s = "a012345", "Insert cut src");
  s := "ab"; Strings.Insert(s, 1, s); Check(s = "aabb", "Insert self");
  s := "ab"; Strings.Append("cd", s); Check(s = "abcd", "Append");
  s := "abcdef"; Strings.Append("ghij", s); Check(s = "abcdefg", "Append cut");
  s := "abcd"; Strings.Delete(s, 1, 2); Check(s = "ad", "Delete");
  s := "abcd"; Strings.Delete(s, 2, 10); Check(s = "ab", "Delete tail");
  s := "abcd"; Strings.Replace("XY", 1, s); Check(s = "aXYd", "Replace");
  Strings.Extract("abcdef", 1, 3, s); Check(s = "bcd", "Extract");
  Strings.Extract("abcdef", 1, 9, t); Check(t = "bcd", "Extract cut");
  Check(Strings.Pos("cd", "abcdcd", 0) = 2, "Pos");
  Check(Strings.Pos("cd", "abcdcd", 3) = 4, "Pos from");
  Check(Strings.Pos("x", "abc", 0) = -1, "Pos none");
  Check(Strings.Pos("", "abc", 1) = 1, "Pos empty");
  s := "aZ1q"; Strings.Cap(s); Check(s = "AZ1Q", "Cap");
  Check(Strings.Compare("ab", "ac") < 0, "Compare <");
  Check(Strings.Compare("abc", "ab") = ord("c"), "Compare >");
  Check(Strings.Compare("ab", "ab") = 0, "Compare =")
end TestStrings;

(*@ purpose: Bit.
    modifies: bad, io
*)
procedure TestBit;
begin
  Check(Bit.And(12, 10) = 8, "And"); Check(Bit.Or(12, 10) = 14, "Or");
  Check(Bit.Xor(12, 10) = 6, "Xor"); Check(Bit.Not(0) = -1, "Not");
  Check(Bit.And(-1, 255) = 255, "And -1"); Check(Bit.Or(-256, 255) = -1, "Or neg");
  Check(Bit.Xor(-1, 5) = -6, "Xor neg"); Check(Bit.Not(min(integer)) = max(integer), "Not min");
  Check(Bit.And(min(integer), -1) = min(integer), "And min")
end TestBit;

(*@ purpose: Целые Conv.
    modifies: bad, io
*)
procedure TestInts;
  var s: array 12 of char; t: array 4 of char; u: array 1 of char;
begin
  Check(Conv.IntVal("  -12x") = -12, "IntVal"); Check(Conv.IntVal("+7") = 7, "IntVal +");
  Check(Conv.IntVal("x1") = 0, "IntVal none"); Check(Conv.IntVal("4294967297") = 1, "IntVal wrap");
  Check(Conv.IntVal("-2147483649") = max(integer), "IntVal wrap -");
  Check(Conv.IntVal("99999999999999999999") = -1, "IntVal sat");
  Check(Conv.LongIntVal("9223372036854775807") = max(longint), "LongIntVal max");
  Check(Conv.LongIntVal("-9223372036854775808") = min(longint), "LongIntVal min");
  Check(Conv.LongIntVal("9223372036854775808") = max(longint), "LongIntVal sat");
  Check(Conv.LongIntVal("-99999999999999999999") = min(longint), "LongIntVal sat -");
  Check(Conv.LongIntVal("  123456789012") = 123456789012, "LongIntVal");
  Conv.ConvInt(min(integer), s); Check(s = "-2147483648", "ConvInt min");
  Conv.ConvInt(0, s); Check(s = "0", "ConvInt 0");
  Conv.ConvInt(12345, t); Check(t = "123", "ConvInt cut");
  u[0] := "x"; Conv.ConvInt(5, u); Check(u[0] = 0X, "ConvInt empty")
end TestInts;

(*@ purpose: Вещественные Conv.
    modifies: bad, io
*)
procedure TestReals;
begin
  R("0.1", -4, 209715, 52428, 209716); R("1.5", 0, 196608, 0, 0);
  R("3.14159265358979323846", 1, 205887, 109090, 23088);
  R("1e308", 1023, 145822, 115445, 233792);
  R("1.7976931348623157e308", 1023, 262143, 262143, 262142);
  R("1.7976931348623158e308", 1023, 262143, 262143, 262142);
  R("1.8e308", Inf, 0, 0, 0); R("4.9e-324", -1074, 131072, 0, 0);
  R("2.4703282292062327e-324", Zero, 0, 0, 0);
  R("2.4703282292062328e-324", -1074, 131072, 0, 0);
  R("2.2250738585072011e-308", -1023, 262143, 262143, 262140);
  R("2.2250738585072014e-308", -1022, 131072, 0, 0);
  R("9007199254740993", 53, 131072, 0, 0); R("9007199254740995", 53, 131072, 0, 4);
  R("9007199254740993.0000000000000000000001", 53, 131072, 0, 2);
  R("  -0.0", Zero, 0, 0, 0); R("-", Zero, 0, 0, 0); R("abc", Zero, 0, 0, 0);
  R("1e", 0, 131072, 0, 0); R("1e+", 0, 131072, 0, 0); R(".5", -1, 131072, 0, 0);
  R("5.", 2, 163840, 0, 0); R("  +12.5e-1x", 0, 163840, 0, 0);
  R("0.000001", -20, 137438, 249946, 252698);
  R("123456789012345678901234567890", 96, 204242, 32694, 28284);
  R("1e-400", Zero, 0, 0, 0); R("1e400", Inf, 0, 0, 0);
  R("0.30000000000000004441", -2, 157286, 104857, 157288);
  R("6.02214076e23", 78, 261168, 189739, 231982); R("1.0E-10", -34, 225179, 257259, 228214);
  R("299792458.0", 28, 146383, 9472, 0);
  Check(Conv.LongRealVal("-2.5") = -2.5D0, "LongRealVal -");
  F("0.1", -4, 209715, 53248); F("3.14159265358979323846", 1, 205887, 110592);
  F("1e308", Inf, 0, 0); F("4.9e-324", Zero, 0, 0); F("6.02214076e23", 78, 261168, 188416);
  F("299792458.0", 28, 146383, 8192)
end TestReals;

begin
  bad := 0;
  TestStrings; TestBit; TestInts; TestReals;
  if bad = 0 then Out.String("StdLibTest: OK") else Out.String("StdLibTest: FAILED") end;
  Out.Ln
end StdLibTest.
