(*@ module: Blk
    kind: service
    purpose: Диск как сервис (docs/KERNEL.md, раздел 18): драйвер VBlk работает в процессе
      этого сервиса, клиенты читают и пишут секторы через заглушку по каналу ядра и не
      знают, где устройство.
    invariant 100: Valid
*)
module Blk;

import VBlk;

const
  Sector* = 512;
  ok* = 0; errDevice* = 1; errRange* = 2; errUnavailable* = 9;

type
  Data* = array Sector of char;

(*@ purpose: Инвариант: состояния у сервиса нет -- истина.
    modifies: -
*)
procedure Valid(): boolean;
begin
  return true
end Valid;

(*@ purpose: Размер диска в секторах; нет диска -- 0 и errDevice.
    modifies: err, io
    example: Size(err) = 2048, err = ok
*)
procedure Size*(var err: integer): longint;
  var result: longint;
begin
  result := 0; err := errDevice;
  if VBlk.Present() then result := VBlk.Size(); err := ok end;
  assert(Valid(), 100);
  return result
end Size;

(*@ purpose: Прочитать сектор s в data.
    pre 20: s >= 0
    modifies: data, err, io
    example: Read(0, data, err) -- err = ok
*)
procedure Read*(s: longint; var data: Data; var err: integer);
begin
  assert(s >= 0, 20);
  if ~VBlk.Present() then err := errDevice
  elsif s >= VBlk.Size() then err := errRange
  elsif VBlk.Read(s, data) then err := ok
  else err := errDevice
  end;
  assert(Valid(), 100)
end Read;

(*@ purpose: Записать data в сектор s.
    pre 20: s >= 0
    modifies: err, io, диск
    example: Write(1, data, err) -- err = ok
*)
procedure Write*(s: longint; data: Data; var err: integer);
begin
  assert(s >= 0, 20);
  if ~VBlk.Present() then err := errDevice
  elsif s >= VBlk.Size() then err := errRange
  elsif VBlk.Write(s, data) then err := ok
  else err := errDevice
  end;
  assert(Valid(), 100)
end Write;

end Blk.
