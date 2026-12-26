(*@ module: KTrap
    kind: system
    purpose: Ошибки времени выполнения и halt в ядре (okc_trap, okc_halt): сообщение -- тем же
      текстом, что у рантайма Linux (okc/rt/okcrt.c), -- в COM2, затем выход из QEMU.
      Исключения процессора (Fault, их ловит KIdt) -- тоже ловушки с кодом 2: первая строка
      -- название (переполнение стека -- stack overflow), вторая -- номер, адрес команды, код
      ошибки и адрес отказа страницы.
    note: Ловушка вида Pre (15) -- нарушено предусловие процедуры сервиса, которую сервер
      вызвал по запросу клиента (V-6): если сервис поставил перехватчик (Catch), он
      получает её (Last) и не возвращается -- ловушка будет у клиента; иначе это ловушка
      вида 1. Выход -- KExit.Stop: в ядре -- запись кода в порт isa-debug-exit (F4h, QEMU
      кончается с кодом 2 * код + 1), в процессе -- системный вызов Exit. Ловушка даёт код 2,
      как на Linux. Report -- сообщение об исключении без выхода (исключение процесса --
      KUser). Своих проверок у процедур с symbol
      нет (Y-3): ловушка внутри okc_trap не может о себе сообщить.
*)
module KTrap;

import KExit, Machine, Serial;

const
  Pre = 15;             (* вид ловушки: предусловие процедуры сервиса (IrCtx.TrapPre) *)
  Guard = 100030H;      (* в блоке загрузки boot.asm: начало сторожевой области под стеком *)
  GuardSize = 200000H;  (* размер сторожевой области: 2 МиБ *)

var
  catch: longint;            (* перехватчик ловушки Pre (адрес процедуры, 0 -- нет) *)
  lcode, lline: integer;     (* последняя ловушка Pre: код и строка *)
  lname: longint;            (* и адрес имени модуля *)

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

(*@ purpose: Вывести в COM2 неотрицательное число n шестнадцатеричными цифрами с H на конце
      (с 0 впереди, если первая цифра -- буква).
    modifies: io
    example: Hex(1080E3H) выводит 1080E3H; Hex(0A0H) выводит 0A0H
*)
procedure Hex(n: longint);
  var d: array 17 of char; k: integer; v: integer;
begin
  k := 0;
  (*@ invariant -: в d[0..k) -- младшие цифры числа
      variant: len(d) - k
  *)
  repeat
    v := short(n mod 16);
    if v < 10 then d[k] := chr(ord("0") + v) else d[k] := chr(ord("A") + v - 10) end;
    n := n div 16; inc(k)
  until (n = 0) or (k = len(d) - 1);
  if d[k - 1] > "9" then d[k] := "0"; inc(k) end;
  (*@ invariant -: выведены цифры d[k..)
      variant: k
  *)
  while k > 0 do dec(k); Serial.Put(Serial.Com2, d[k]) end;
  Serial.Put(Serial.Com2, "H")
end Hex;

(*@ purpose: Кончить работу с кодом code.
    modifies: io
    example: Stop(2)
*)
procedure Stop(code: integer);
begin
  KExit.Stop(code)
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
      строка с 0X по адресу name (0 или пустая строка -- места нет).
    symbol: okc_trap
    modifies: io
    example: Runtime error: array bound error on line 12 in module M
*)
procedure Trap*(kind, code: integer; name: longint; line: integer);
  var c: longint;
begin
  if kind = Pre then
    lcode := code; lname := name; lline := line;
    if catch # 0 then Machine.Call(catch, 0) end;
    kind := 1
  end;
  Message(kind, code);
  if (kind # 6) & (kind # 7) & (kind <= 14) & (name # 0) then
    if Machine.Get8(name) # 0 then
      Str(" on line "); Num(line); Str(" in module "); c := name;
      (*@ invariant -: выведены знаки имени до адреса c
          variant: name + 256 - c
      *)
      while (c < name + 256) & (Machine.Get8(c) # 0) do
        Serial.Put(Serial.Com2, chr(short(Machine.Get8(c)))); inc(c)
      end
    end
  end;
  Serial.Put(Serial.Com2, 0AX);
  Stop(2)
end Trap;

(*@ purpose: Передавать ловушки Pre процедуре по адресу fn (без параметров, не возвращается;
      0 -- не передавать).
    modifies: catch
    example: Catch(Machine.ProcAdr(Caught)) в KSvc
*)
procedure Catch*(fn: longint);
begin
  catch := fn
end Catch;

(*@ purpose: Последняя ловушка Pre: код, адрес имени модуля (строка с 0X) и строка.
    modifies: code, name, line
    example: Last(code, name, line) в перехватчике
*)
procedure Last*(var code: integer; var name: longint; var line: integer);
begin
  code := lcode; name := lname; line := lline
end Last;

(*@ purpose: Вывести в COM2 название исключения процессора номер v (Intel SDM, том 3,
      раздел 6.15).
    modifies: io
    example: Name(14) выводит page fault
*)
procedure Name(v: integer);
begin
  case v of
    0: Str("divide error")
  | 1: Str("debug exception")
  | 2: Str("NMI")
  | 3: Str("breakpoint")
  | 4: Str("overflow")
  | 5: Str("BOUND range exceeded")
  | 6: Str("invalid opcode")
  | 7: Str("device not available")
  | 8: Str("double fault")
  | 10: Str("invalid TSS")
  | 11: Str("segment not present")
  | 12: Str("stack-segment fault")
  | 13: Str("general protection fault")
  | 14: Str("page fault")
  | 16: Str("x87 floating-point error")
  | 17: Str("alignment check")
  | 18: Str("machine check")
  | 19: Str("SIMD floating-point exception")
  | 20: Str("virtualization exception")
  | 21: Str("control protection exception")
  else Str("processor exception")
  end
end Name;

(*@ purpose: Сообщить в COM2 об исключении процессора номер vector с кадром прерывания по адресу
      frame (первое слово -- адрес команды), кодом ошибки code и адресом отказа страницы addr:
      первая строка -- название (overflow -- stack overflow), вторая -- подробности.
    pre 20: (vector >= 0) & (vector < 32) & (frame # 0)
    modifies: io
    example: Report(14, frame, 6, 0, false): Runtime error: page fault
*)
procedure Report*(vector: integer; frame, code, addr: longint; overflow: boolean);
begin
  assert((vector >= 0) & (vector < 32) & (frame # 0), 20);
  Str("Runtime error: ");
  if overflow then Str("stack overflow") else Name(vector) end;
  Serial.Put(Serial.Com2, 0AX);
  Str("exception "); Num(vector); Str(" at "); Hex(Machine.Get64(frame));
  Str(", code "); Hex(code);
  if vector = 14 then Str(", address "); Hex(addr) end;
  Serial.Put(Serial.Com2, 0AX)
end Report;

(*@ purpose: Исключение процессора в ядре (номер vector, кадр frame, код ошибки code):
      сообщение (Report) и выход с кодом 2. Отказ страницы в сторожевой области под стеком --
      переполнение стека.
    pre 20: (vector >= 0) & (vector < 32) & (frame # 0)
    modifies: io
    example: Fault(14, frame, 2): Runtime error: page fault
*)
procedure Fault*(vector: integer; frame, code: longint);
  var addr, guard: longint;
begin
  assert((vector >= 0) & (vector < 32) & (frame # 0), 20);
  addr := 0;
  if vector = 14 then addr := Machine.ReadCR(2) end;
  guard := Machine.Get64(Guard);
  Report(vector, frame, code, addr, (vector = 14) & (addr >= guard) & (addr < guard + GuardSize));
  Stop(2)
end Fault;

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
