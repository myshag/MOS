(*@ module: NamesTest
    kind: test
    purpose: Тесты контракта Names.
*)
module NamesTest;

import Names, Out, Strings;

var
  t: Names.Table;
  s, r: array 64 of char;
  a, b, c, i: integer;

begin
  t := Names.New();
  assert(Names.Count(t) = 0);
  assert(Names.Find(t, "x") = -1);
  assert(Names.CanIntern(t, "x"));

  (* первое имя и повтор *)
  a := Names.Intern(t, "abc");
  assert(a = 0);
  assert(Names.Count(t) = 1);
  assert(Names.Intern(t, "abc") = a);
  assert(Names.Count(t) = 1);
  assert(Names.Find(t, "abc") = a);
  assert(Names.Length(t, a) = 3);
  Names.Get(t, a, s);
  assert(s = "abc");

  (* различные имена, в том числе с общим началом *)
  b := Names.Intern(t, "ab");
  c := Names.Intern(t, "abcd");
  assert((b = 1) & (c = 2));
  assert(Names.Find(t, "ab") = b);
  assert(Names.Find(t, "abcd") = c);
  assert(Names.Find(t, "abd") = -1);
  assert(Names.Intern(t, "a") = 3);
  Names.Get(t, c, s);
  assert(s = "abcd");

  (* много имён: коллизии хеш-таблицы *)
  for i := 1 to 2000 do
    copy("n", r);
    Strings.Append("x", r);
    r[2] := chr(ord("a") + i mod 26);
    r[3] := chr(ord("a") + (i div 26) mod 26);
    r[4] := chr(ord("a") + (i div 676) mod 26);
    r[5] := 0X;
    a := Names.Intern(t, r);
    assert(Names.Find(t, r) = a)
  end;
  assert(Names.Count(t) > 1000);
  r := "nxbaa";
  Names.Get(t, Names.Find(t, r), s);
  assert(s = r);

  (* длинное имя *)
  copy("abcdefghijklmnopqrstuvwxyz0123456789abcdefghijklmnopqrstuvwxyz", r);
  a := Names.Intern(t, r);
  Names.Get(t, a, s);
  assert(s = r);

  Out.String("NamesTest: OK"); Out.Ln
end NamesTest.
