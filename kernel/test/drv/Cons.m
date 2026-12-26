(*@ module: Cons
    kind: service
    path: /dev/cons
    purpose: Консоль как сервис (docs/KERNEL.md, разделы 18, 20, 21): драйвер клавиатуры VKbd
      работает в процессе этого сервиса, клиенты читают знаки с клавиатуры и выводят текст в
      COM1 через заглушку по каналу ядра.
    invariant 100: Valid
*)
module Cons;

import Out, VKbd;

const
  Line* = 128;
  ok* = 0; errUnavailable* = 9;

type
  Text* = array Line of char;

(*@ purpose: Инвариант: состояния у сервиса нет -- истина.
    modifies: -
*)
procedure Valid(): boolean;
begin
  return true
end Valid;

(*@ purpose: Запустить клавиатуру (VKbd.Start; повторный вызов -- ничего).
    modifies: err, io
    example: Start(err) -- err = ok
*)
procedure Start*(var err: integer);
begin
  VKbd.Start; err := ok;
  assert(Valid(), 100)
end Start;

(*@ purpose: Следующий знак с клавиатуры; ждать, пока его нет.
    modifies: err, io
    example: Read(err) = "H" после нажатия Shift+H
*)
procedure Read*(var err: integer): char;
  var result: char;
begin
  result := VKbd.Read(); err := ok;
  assert(Valid(), 100);
  return result
end Read;

(*@ purpose: Вывести текст s до 0X в COM1.
    modifies: err, io
    example: s := "hello"; Write(s, err)
*)
procedure Write*(s: Text; var err: integer);
  var j: integer;
begin
  j := 0;
  (*@ invariant -: знаки до j выведены
      variant: Line - j
  *)
  while (j < Line) & (s[j] # 0X) do Out.Char(s[j]); inc(j) end;
  err := ok;
  assert(Valid(), 100)
end Write;

end Cons.
