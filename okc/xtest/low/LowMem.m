(*@ module: LowMem
    kind: system
    purpose: Проверка процедур Machine, которые работают и на Linux: адреса, чтение и запись
      по адресу, копирование, заполнение, счётчик тактов (docs/KERNEL.md, раздел 3).
*)
module LowMem;

import Machine, Out;

var
  a: array 16 of integer;
  s: array 16 of char;

(*@ purpose: Запись и чтение по адресу: квадраты в a через Put32 и сумма через Get32, байты
      и 64-битное слово.
    modifies: a, io
    example: 1240
*)
procedure Access*;
  var i: integer; sum, base, w: longint;
begin
  base := Machine.Adr(a); sum := 0;
  for i := 0 to 15 do Machine.Put32(base + 4 * i, i * i) end;
  for i := 0 to 15 do sum := sum + Machine.Get32(base + 4 * i) end;
  Out.Int(short(sum), 0); Out.Char(" "); Out.Int(a[15], 0); Out.Ln;
  Machine.Put64(base, -2); w := Machine.Get64(base);
  Out.Int(a[0], 0); Out.Char(" "); Out.Int(a[1], 0); Out.Char(" ");
  Out.Int(short(Machine.Get8(base)), 0); Out.Char(" "); Out.Int(short(Machine.Get16(base + 6)), 0);
  Out.Char(" "); Out.Int(short(w + 1), 0); Out.Ln
end Access;

(*@ purpose: Fill и Copy (с перекрытием -- как memmove) над строкой s.
    modifies: s, io
    example: xxxxxxxx / ababcdef / cdefghgh
*)
procedure Bytes*;
  var base: longint;
begin
  base := Machine.Adr(s);
  Machine.Fill(base, 8, ord("x")); Machine.Put8(base + 8, 0);
  Out.String(s); Out.Ln;
  s := "abcdefgh"; Machine.Copy(base, base + 2, 6);
  Out.String(s); Out.Ln;
  s := "abcdefgh"; Machine.Copy(base + 2, base, 6);
  Out.String(s); Out.Ln
end Bytes;

(*@ purpose: Счётчик тактов растёт.
    modifies: io
    example: tsc ok
*)
procedure Clock*;
  var t0, t1: longint;
begin
  t0 := Machine.Rdtsc(); t1 := Machine.Rdtsc();
  if t1 >= t0 then Out.String("tsc ok") else Out.String("tsc back") end;
  Out.Ln
end Clock;

end LowMem.
