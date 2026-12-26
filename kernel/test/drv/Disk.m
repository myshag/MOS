(*@ module: Disk
    kind: service
    purpose: Диски virtio 1.0 как сервис (docs/KERNEL.md, раздел 19): драйвер MBlk работает в
      процессе этого сервиса за IOMMU, клиенты читают и пишут секторы через заглушку по
      каналу ядра; Probe -- проверка, что диск не пишет в память, которую ему не отдали.
    invariant 100: Valid
*)
module Disk;

import MBlk;

const
  Sector* = 512;
  ok* = 0; errDevice* = 1; errRange* = 2; errUnavailable* = 9;
  Blocked* = 1; Intact* = 2;   (* биты результата Probe *)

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
  result := MBlk.Units(); err := ok;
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
  if u < MBlk.Units() then result := MBlk.Size(u); err := ok end;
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
  if u >= MBlk.Units() then err := errDevice
  elsif s >= MBlk.Size(u) then err := errRange
  elsif MBlk.Read(u, s, data) then err := ok
  else err := errDevice
  end;
  assert(Valid(), 100)
end Read;

(*@ purpose: Записать data в сектор s диска u.
    pre 20: (u >= 0) & (s >= 0)
    modifies: err, io, диск
    example: Write(0, 1, data, err) -- err = ok
*)
procedure Write*(u: integer; s: longint; data: Data; var err: integer);
begin
  assert((u >= 0) & (s >= 0), 20);
  if u >= MBlk.Units() then err := errDevice
  elsif s >= MBlk.Size(u) then err := errRange
  elsif MBlk.Write(u, s, data) then err := ok
  else err := errDevice
  end;
  assert(Valid(), 100)
end Write;

(*@ purpose: Проверка IOMMU на диске u (MBlk.Probe; диск после неё не работает): результат --
      Blocked, если диск не пустили в чужую память, плюс Intact, если она цела.
    pre 20: u >= 0
    post 60: (result >= 0) & (result <= Blocked + Intact)
    modifies: err, io
    example: Probe(1, err) = Blocked + Intact
*)
procedure Probe*(u: integer; var err: integer): integer;
  var result: integer; intact: boolean;
begin
  assert(u >= 0, 20);
  result := 0; err := errDevice;
  if u < MBlk.Units() then
    err := ok;
    if MBlk.Probe(u, intact) = MBlk.Broken then result := Blocked end;
    if intact then result := result + Intact end
  end;
  assert((result >= 0) & (result <= Blocked + Intact), 60);
  assert(Valid(), 100);
  return result
end Probe;

end Disk.
