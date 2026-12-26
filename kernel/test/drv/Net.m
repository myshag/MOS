(*@ module: Net
    kind: service
    path: /dev/net
    purpose: Сетевая карта как сервис (docs/KERNEL.md, разделы 18, 20, 21): драйвер VNet работает в
      процессе этого сервиса, клиенты узнают адрес MAC, отправляют и принимают кадры
      Ethernet через заглушку по каналу ядра и не знают, где устройство.
    note: Имя параметра ожидания -- block (wait -- стандартное имя, L-16).
    invariant 100: Valid
*)
module Net;

import VNet;

const
  Frame* = 1514; Mac* = 6;
  ok* = 0; errDevice* = 1; errSize* = 2; errEmpty* = 3; errUnavailable* = 9;

type
  Data* = array Frame of char;
  Addr* = array Mac of char;

(*@ purpose: Инвариант: состояния у сервиса нет -- истина.
    modifies: -
*)
procedure Valid(): boolean;
begin
  return true
end Valid;

(*@ purpose: Адрес MAC карты -- в mac; карты нет -- errDevice.
    modifies: mac, err, io
    example: Address(mac, err) -- 52:54:00:12:34:56, err = ok
*)
procedure Address*(var mac: Addr; var err: integer);
begin
  if VNet.Present() then VNet.Address(mac); err := ok else err := errDevice end;
  assert(Valid(), 100)
end Address;

(*@ purpose: Отправить кадр Ethernet data[0 .. n); длина вне 14 .. Frame -- errSize, карты
      нет -- errDevice.
    modifies: err, io
    example: Send(data, 42, err) -- err = ok
*)
procedure Send*(data: Data; n: integer; var err: integer);
begin
  if (n < 14) or (n > Frame) then err := errSize
  elsif VNet.Send(data, n) then err := ok
  else err := errDevice
  end;
  assert(Valid(), 100)
end Send;

(*@ purpose: Следующий принятый кадр -- в data, результат -- его длина. Кадра нет: block --
      ждать его; ~block -- 0 и errEmpty. Карты нет -- 0 и errDevice.
    post 60: (result >= 0) & (result <= Frame)
    modifies: data, err, io
    example: n := Receive(data, true, err) -- n = 42, err = ok
*)
procedure Receive*(var data: Data; block: boolean; var err: integer): integer;
  var result: integer;
begin
  result := 0;
  if ~VNet.Present() then err := errDevice
  else
    result := VNet.Receive(data, block);
    if result > 0 then err := ok else err := errEmpty end
  end;
  assert((result >= 0) & (result <= Frame), 60);
  assert(Valid(), 100);
  return result
end Receive;

end Net.
