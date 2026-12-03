(*@ module: KTrap
    kind: system
    purpose: Ошибки времени выполнения и halt в ядре (okc_trap, okc_halt): сообщение -- тем же
      текстом, что у рантайма Linux (okc/rt/okcrt.c), -- в COM2, затем выход из QEMU.
    note: Выход -- запись кода в порт isa-debug-exit (F4h): QEMU кончается с кодом
      2 * код + 1. Ловушка даёт код 2, как на Linux. Своих проверок у процедур с symbol
      нет (Y-3): ловушка внутри okc_trap не может о себе сообщить.
*)
module KTrap;

import Machine, Serial;

const Exit = 0F4H;   (* порт isa-debug-exit *)

(*@ purpose: Вывести строку s в COM2.
    modifies: io
    example: Str("Runtime error: ")
*)
procedure Str(s: array of char);
  var i: integer;
begin
  i := 0;
  (*@ invariant -: выведены знаки s[0..i)
      variant: len(s) - i
  *)
  while (i < len(s)) & (s[i] # 0X) do Serial.Put(Serial.Com2, s[i]); inc(i) end
end Str;

(*@ purpose: Вывести в COM2 неотрицательное число n десятичными цифрами.
    modifies: io
    example: Num(368)
*)
procedure Num(n: integer);
  var d: array 12 of char; k: integer;
begin
  k := 0;
  (*@ invariant -: в d[0..k) -- младшие цифры числа
      variant: len(d) - k
  *)
  repeat d[k] := chr(ord("0") + n mod 10); n := n div 10; inc(k) until (n = 0) or (k = len(d));
  (*@ invariant -: выведены цифры d[k..)
      variant: k
  *)
  while k > 0 do dec(k); Serial.Put(Serial.Com2, d[k]) end
end Num;

(*@ purpose: Кончить работу машины с кодом code.
    modifies: io
    example: Stop(2)
*)
procedure Stop(code: integer);
  var i: integer;
begin
  Machine.Out32(Exit, code);
  for i := 1 to max(integer) - 1 do Machine.Cli; Machine.Hlt end (* без isa-debug-exit *)
end Stop;

(*@ purpose: Вывести в COM2 текст ловушки вида kind с кодом code (без места).
    modifies: io
    example: Message(1, 21): Runtime error: assertion failed (21)
*)
procedure Message(kind, code: integer);
begin
  Str("Runtime error: ");
  case kind of
    1: Str("assertion failed ("); Num(code); Str(")")
  | 2: Str("array bound error")
  | 3: Str("null pointer error")
  | 4: Str("DIV or MOD by zero")
  | 5: Str("no matching label in CASE statement")
  | 6: Str("string copy overflows destination")
  | 7: Str("out of memory")
  | 9: Str("function failed to return a result")
  | 10: Str("linear slot is not empty")
  | 11: Str("linear value is lost")
  | 12: Str("message is not allowed by the contract")
  | 13: Str("unexpected message")
  | 14: Str("deadlock")
  else Str("file is not open")
  end
end Message;

(*@ purpose: okc_trap: ловушка вида kind с кодом code в строке line модуля, имя которого --
      строка с 0X по адресу name.
    symbol: okc_trap
    modifies: io
    example: Runtime error: array bound error on line 12 in module M
*)
procedure Trap*(kind, code: integer; name: longint; line: integer);
  var c: longint;
begin
  Message(kind, code);
  if (kind # 6) & (kind # 7) & (kind <= 14) & (Machine.Get8(name) # 0) then
    Str(" on line "); Num(line); Str(" in module "); c := name;
    (*@ invariant -: выведены знаки имени до адреса c
        variant: name + 256 - c
    *)
    while (c < name + 256) & (Machine.Get8(c) # 0) do
      Serial.Put(Serial.Com2, chr(short(Machine.Get8(c)))); inc(c)
    end
  end;
  Serial.Put(Serial.Com2, 0AX);
  Stop(2)
end Trap;

(*@ purpose: okc_halt: halt(code) -- кончить работу с кодом code.
    symbol: okc_halt
    modifies: io
    example: Halt(3): QEMU кончается с кодом 7
*)
procedure Halt*(code: integer);
begin
  Stop(code)
end Halt;

end KTrap.
