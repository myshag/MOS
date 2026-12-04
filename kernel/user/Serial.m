(*@ module: Serial
    kind: system
    purpose: Serial процесса (docs/KERNEL.md, раздел 11): тот же интерфейс, что у
      kernel/Serial.m, но вывод -- системный вызов Write ядра (fd 1 -- COM1, fd 2 -- COM2).
      Поверх него работают те же Out, Err и KTrap, что в ядре.
    note: Вывод копится по строкам (буфер на порт): перевод строки, полный буфер и Flush
      (KExit перед концом процесса) отдают его ядру.
*)
module Serial;

import Machine;

const
  Com1* = 3F8H;   (* порт Out *)
  Com2* = 2F8H;   (* порт Err *)
  Write = 1;      (* номер вызова Write *)
  Cap = 256;      (* буфер порта *)

var
  buf: array 2, Cap of char;
  fill: array 2 of integer;

(*@ purpose: Отдать ядру накопленный вывод порта k (0 -- COM1, 1 -- COM2).
    pre 20: (k = 0) or (k = 1)
    modifies: fill, io
    example: Drain(0)
*)
procedure Drain(k: integer);
  var r: longint;
begin
  assert((k = 0) or (k = 1), 20);
  if fill[k] > 0 then
    r := Machine.Syscall(Write, k + 1, Machine.Adr(buf[k]), fill[k], 0); fill[k] := 0
  end
end Drain;

(*@ purpose: Отдать ядру весь накопленный вывод.
    modifies: fill, io
    example: Flush перед концом процесса
*)
procedure Flush*;
begin
  Drain(0); Drain(1)
end Flush;

(*@ purpose: Вывести знак c в порт base.
    pre 20: (base = Com1) or (base = Com2)
    modifies: buf, fill, io
    example: Put(Com1, "A")
*)
procedure Put*(base: integer; c: char);
  var k: integer;
begin
  assert((base = Com1) or (base = Com2), 20);
  if base = Com1 then k := 0 else k := 1 end;
  buf[k, fill[k]] := c; inc(fill[k]);
  if (c = 0AX) or (fill[k] = Cap) then Drain(k) end
end Put;

(*@ purpose: Вывести в порт base знаки s до 0X.
    pre 20: (base = Com1) or (base = Com2)
    modifies: buf, fill, io
    example: Text(Com1, "hello")
*)
procedure Text*(base: integer; s: array of char);
  var i: integer;
begin
  assert((base = Com1) or (base = Com2), 20);
  i := 0;
  (*@ invariant -: выведены знаки s[0..i)
      variant: len(s) - i
  *)
  while (i < len(s)) & (s[i] # 0X) do Put(base, s[i]); inc(i) end
end Text;

(*@ purpose: Вывести в порт base число n десятичными цифрами, справа в поле ширины w (как
      printf "%*ld").
    pre 20: (base = Com1) or (base = Com2)
    modifies: buf, fill, io
    example: Number(Com1, -42, 5) -- "  -42"
*)
procedure Number*(base: integer; n: longint; w: integer);
  var d: array 24 of char; k, i: integer; neg: boolean;
begin
  assert((base = Com1) or (base = Com2), 20);
  neg := n < 0; k := 0;
  (*@ invariant -: в d[0..k) -- младшие цифры модуля числа
      variant: len(d) - k
  *)
  repeat (* цифры с конца; у отрицательного n -- цифры модуля *)
    if neg then i := short((10 - n mod 10) mod 10); n := (n + i) div 10
    else i := short(n mod 10); n := n div 10
    end;
    d[k] := chr(ord("0") + i); inc(k)
  until (n = 0) or (k = len(d) - 1);
  if neg then d[k] := "-"; inc(k) end;
  for i := k + 1 to w do Put(base, " ") end;
  (*@ invariant -: выведены знаки d[k..)
      variant: k
  *)
  while k > 0 do dec(k); Put(base, d[k]) end
end Number;

end Serial.
