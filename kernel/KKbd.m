(*@ module: KKbd
    kind: system
    purpose: Клавиатура PS/2 (IRQ 1): коды клавиш набора 1 -- в знаки (раскладка US, Shift),
      очередь знаков и чтение с ожиданием.
    note: Обработчик кладёт знак в кольцевую очередь buf[head..tail), читатель забирает из
      неё; обработчик меняет только tail, читатель -- только head. Индексы читаются
      volatile, знак -- при запрещённых прерываниях (Cli/Sti -- барьеры для компилятора).
      Отпускание клавиш и клавиши без знака пропускаются; знаки сверх Size теряются.
*)
module KKbd;

import KIdt, KPic, Machine;

const
  Size = 64;            (* очередь знаков *)
  Data = 60H;           (* порт данных контроллера 8042 *)
  Status = 64H;         (* порт состояния: бит 0 -- есть данные *)

var
  buf: array Size of char;
  head, tail: integer;
  shift: boolean;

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

(*@ purpose: Прерывание клавиатуры (IRQ 1): прочитать код, учесть Shift, знак -- в очередь.
    interrupt: IRQ 1, вектор 33
    modifies: buf, tail, shift, io
*)
procedure Key;
  var code: integer; c: char;
begin
  code := Machine.In8(Data);
  if (code = 2AH) or (code = 36H) then shift := true
  elsif (code = 0AAH) or (code = 0B6H) then shift := false
  elsif code < 80H then
    c := Char(code, shift);
    if (c # 0X) & ((tail + 1) mod Size # head) then buf[tail] := c; tail := (tail + 1) mod Size
    end
  end;
  KPic.Done(1)
end Key;

(*@ purpose: В очереди есть знак.
    modifies: -
    example: Ready() -- ложь, пока не нажата клавиша
*)
procedure Ready*(): boolean;
  var result: boolean;
begin
  result := Machine.Get32(Machine.Adr(head)) # Machine.Get32(Machine.Adr(tail));
  return result
end Ready;

(*@ purpose: Следующий знак с клавиатуры; ждать, пока его нет (прерывания должны быть
      разрешены).
    modifies: head, io
    example: Read() = "a" после нажатия клавиши A
*)
procedure Read*(): char;
  var result: char;
begin
  (*@ invariant -: очередь пуста
      variant: 0
  *)
  while ~Ready() do Machine.Hlt end;
  Machine.Cli;
  result := buf[head]; head := (head + 1) mod Size;
  Machine.Sti;
  return result
end Read;

(*@ purpose: Очистить буфер контроллера, поставить обработчик, разрешить IRQ 1 и прерывания.
    modifies: head, tail, shift, io
    example: Setup в теле модуля
*)
procedure Setup;
  var i, c: integer;
begin
  head := 0; tail := 0; shift := false; i := 0;
  (*@ invariant -: прочитано i байтов из буфера контроллера
      variant: 16 - i
  *)
  while (Machine.In8(Status) mod 2 = 1) & (i < 16) do c := Machine.In8(Data); inc(i) end;
  KIdt.Set(KPic.Base + 1, Machine.ProcAdr(Key), 0);
  KPic.Enable(1);
  Machine.Sti
end Setup;

begin
  Setup
end KKbd.
