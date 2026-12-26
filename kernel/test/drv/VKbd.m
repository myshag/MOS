(*@ module: VKbd
    kind: system
    purpose: Драйвер клавиатуры PS/2 в кольце 3 (docs/KERNEL.md, разделы 18, 20): устройство 0
      процесса -- ISA "isa:0060:0005:0001" (порты 60h..64h, линия 1). Коды клавиш набора 1 --
      в знаки (раскладка US, Shift, как KKbd), очередь знаков и чтение с ожиданием.
    note: Прерывание приходит пробуждением: ядро при прерывании запрещает линию 1 и считает
      его, Wait ждёт счёта, драйвер вычерпывает буфер контроллера (порт данных Io(0), бит 0
      порта состояния Io(0) + 4 -- есть байт) и зовёт Ack -- линия снова разрешена. Очередь
      buf[head..tail) ведёт одна задача процесса. Отпускания клавиш и клавиши без знака
      пропускаются; знаки сверх Room теряются.
*)
module VKbd;

import Dev, Machine;

const
  Room = 64;            (* очередь знаков *)
  Stale = 16;           (* байтов старого буфера контроллера, не больше *)

var
  buf: array Room of char;
  head, tail, io: integer;
  shift, started: boolean;

(*@ purpose: Знак c позиции k строки row или 0X, если k вне строки.
    pre 20: k >= 0
    modifies: -
    example: At("qwertyuiop[]", 0) = "q"
*)
procedure At(row: array of char; k: integer): char;
  var result: char;
begin
  assert(k >= 0, 20);
  result := 0X;
  if k < len(row) then result := row[k] end;
  return result
end At;

(*@ purpose: Знак клавиши с кодом нажатия code (набор 1, US) при нажатом Shift (up); 0X --
      клавиша без знака.
    pre 20: (code >= 0) & (code < 80H)
    modifies: -
    example: Char(10H, false) = "q"; Char(02H, true) = "!"
*)
procedure Char(code: integer; up: boolean): char;
  var result: char; k: integer;
begin
  assert((code >= 0) & (code < 80H), 20);
  result := 0X;
  if (code >= 02H) & (code <= 0DH) then
    k := code - 02H;
    if up then result := At("!@#$%^&*()_+", k) else result := At("1234567890-=", k) end
  elsif (code >= 10H) & (code <= 1BH) then
    k := code - 10H;
    if up then result := At("QWERTYUIOP{}", k) else result := At("qwertyuiop[]", k) end
  elsif (code >= 1EH) & (code <= 29H) then
    k := code - 1EH;
    if up then result := At('ASDFGHJKL:"~', k) else result := At("asdfghjkl;'`", k) end
  elsif (code >= 2BH) & (code <= 35H) then
    k := code - 2BH;
    if up then result := At("|ZXCVBNM<>?", k) else result := At("\zxcvbnm,./", k) end
  elsif code = 0EH then result := 08X
  elsif code = 0FH then result := 09X
  elsif code = 1CH then result := 0AX
  elsif code = 39H then result := " "
  end;
  return result
end Char;

(*@ purpose: Учесть код code с контроллера: Shift -- запомнить, нажатие клавиши со знаком --
      знак в очередь (если есть место).
    pre 20: (code >= 0) & (code < 100H)
    modifies: buf, tail, shift
    example: Take(23H) -- в очередь "h"
*)
procedure Take(code: integer);
  var c: char;
begin
  assert((code >= 0) & (code < 100H), 20);
  if (code = 2AH) or (code = 36H) then shift := true
  elsif (code = 0AAH) or (code = 0B6H) then shift := false
  elsif code < 80H then
    c := Char(code, shift);
    if (c # 0X) & ((tail + 1) mod Room # head) then buf[tail] := c; tail := (tail + 1) mod Room
    end
  end
end Take;

(*@ purpose: Вычерпать буфер контроллера: каждый байт -- в Take.
    pre 20: io > 0
    modifies: buf, tail, shift, io
    example: Drain после Dev.Wait(0)
*)
procedure Drain;
  var n: integer;
begin
  assert(io > 0, 20);
  n := 0;
  (*@ invariant -: прочитано n байтов контроллера
      variant: Room - n
  *)
  while (Machine.In8(io + 4) mod 2 = 1) & (n < Room) do
    Take(Machine.In8(io) mod 100H); inc(n)
  end
end Drain;

(*@ purpose: Запустить клавиатуру: очистить буфер контроллера (старые байты не знаки),
      разрешить линию (Dev.Ack). Повторный вызов и вызов без устройства -- ничего.
    modifies: head, tail, shift, io, started, линия 1
    example: Start; Start -- второй вызов ничего не делает
*)
procedure Start*;
  var n, c: integer;
begin
  if ~started & (Dev.Count() > 0) then
    io := Dev.Io(0);
    if io > 0 then
      head := 0; tail := 0; shift := false; n := 0;
      (*@ invariant -: прочитано n старых байтов контроллера
          variant: Stale - n
      *)
      while (Machine.In8(io + 4) mod 2 = 1) & (n < Stale) do c := Machine.In8(io); inc(n) end;
      started := true;
      Dev.Ack(0)
    end
  end
end Start;

(*@ purpose: В очереди есть знак (без ожидания; байты контроллера сначала вычерпываются).
    modifies: buf, tail, shift, io
    example: Ready() -- ложь, пока не нажата клавиша
*)
procedure Ready*(): boolean;
  var result: boolean;
begin
  Start;
  if started then Drain end;
  result := head # tail;
  return result
end Ready;

(*@ purpose: Следующий знак с клавиатуры; ждать прерывания (Dev.Wait), пока его нет. Без
      устройства -- 0X.
    modifies: head, buf, tail, shift, io, задачи
    example: Read() = "a" после нажатия клавиши A
*)
procedure Read*(): char;
  var result: char;
begin
  Start; result := 0X;
  if started then
    (*@ invariant -: очередь пуста
        variant: -
    *)
    while head = tail do Dev.Wait(0); Drain; Dev.Ack(0) end;
    result := buf[head]; head := (head + 1) mod Room
  end;
  return result
end Read;

end VKbd.
