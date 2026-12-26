(*@ module: Serial
    kind: system
    purpose: Последовательные порты COM1 (вывод Out) и COM2 (вывод Err и сообщения о
      ловушках): начальная настройка и вывод знака.
    note: 115200 бод, 8 бит, без чётности, без прерываний; перед выводом знака ждём, пока
      освободится регистр передатчика (не дольше Wait опросов).
*)
module Serial;

import Machine;

const
  Com1* = 3F8H;   (* порт Out *)
  Com2* = 2F8H;   (* порт Err *)
  Wait = 1000000;   (* наибольшее ожидание передатчика (в опросах) *)

var ready: array 2 of boolean;   (* порт настроен: 0 -- COM1, 1 -- COM2 *)

(*@ purpose: Настроить порт base.
    pre 20: (base = Com1) or (base = Com2)
    modifies: io
    example: Setup(Com1)
*)
procedure Setup(base: integer);
begin
  assert((base = Com1) or (base = Com2), 20);
  Machine.Out8(base + 1, 0);       (* без прерываний *)
  Machine.Out8(base + 3, 80H);     (* делитель скорости *)
  Machine.Out8(base, 1); Machine.Out8(base + 1, 0);
  Machine.Out8(base + 3, 3);       (* 8 бит, без чётности, 1 стоп-бит *)
  Machine.Out8(base + 2, 0C7H);    (* очередь FIFO *)
  Machine.Out8(base + 4, 3)        (* DTR, RTS *)
end Setup;

(*@ purpose: Вывести знак c в порт base (настроив его при первом выводе).
    pre 20: (base = Com1) or (base = Com2)
    modifies: ready, io
    example: Put(Com1, "A")
*)
procedure Put*(base: integer; c: char);
  var k, tries: integer;
begin
  assert((base = Com1) or (base = Com2), 20);
  if base = Com1 then k := 0 else k := 1 end;
  if ~ready[k] then Setup(base); ready[k] := true end;
  tries := 0;
  (*@ invariant -: регистр передатчика был занят tries раз
      variant: Wait - tries
  *)
  while (tries < Wait) & (Machine.In8(base + 5) div 32 mod 2 = 0) do
    Machine.Pause; inc(tries)
  end;
  Machine.Out8(base, ord(c))
end Put;

(*@ purpose: Вывести в порт base знаки s до 0X.
    pre 20: (base = Com1) or (base = Com2)
    modifies: ready, io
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
    modifies: ready, io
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
