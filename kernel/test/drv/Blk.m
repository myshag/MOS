(*@ module: Blk
    kind: service
    purpose: Диски как сервис (docs/KERNEL.md, раздел 18): драйвер VBlk работает в процессе
      этого сервиса, клиенты читают и пишут секторы дисков процесса через заглушку по каналу
      ядра и не знают, где устройство.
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

(*@ purpose: Дисков у сервиса.
    post 60: result >= 0
    modifies: err, io
    example: Units(err) = 2
*)
procedure Units*(var err: integer): integer;
  var result: integer;
begin
  result := VBlk.Units(); err := ok;
  assert(result >= 0, 60);
  assert(Valid(), 100);
  return result
end Units;

(*@ purpose: Размер диска u в секторах; нет диска -- 0 и errDevice.
    pre 20: u >= 0
    modifies: err, io
    example: Size(0, err) = 2048, err = ok
*)
procedure Size*(u: integer; var err: integer): longint;
  var result: longint;
begin
  assert(u >= 0, 20);
  result := 0; err := errDevice;
  if u < VBlk.Units() then result := VBlk.Size(u); err := ok end;
  assert(Valid(), 100);
  return result
end Size;

(*@ purpose: Прочитать сектор s диска u в data.
    pre 20: (u >= 0) & (s >= 0)
    modifies: data, err, io
    example: Read(0, 0, data, err) -- err = ok
*)
procedure Read*(u: integer; s: longint; var data: Data; var err: integer);
begin
  assert((u >= 0) & (s >= 0), 20);
  if u >= VBlk.Units() then err := errDevice
  elsif s >= VBlk.Size(u) then err := errRange
  elsif VBlk.Read(u, s, data) then err := ok
  else err := errDevice
  end;
  assert(Valid(), 100)
end Read;

(*@ purpose: Записать data в сектор s диска u.
    pre 20: (u >= 0) & (s >= 0)
    modifies: err, io, диск
    example: Write(1, 1, data, err) -- err = ok
*)
procedure Write*(u: integer; s: longint; data: Data; var err: integer);
begin
  assert((u >= 0) & (s >= 0), 20);
  if u >= VBlk.Units() then err := errDevice
  elsif s >= VBlk.Size(u) then err := errRange
  elsif VBlk.Write(u, s, data) then err := ok
  else err := errDevice
  end;
  assert(Valid(), 100)
end Write;

end Blk.
