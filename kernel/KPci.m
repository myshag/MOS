(*@ module: KPci
    kind: system
    purpose: Шина PCI через порты конфигурации (механизм 1, порты CF8h и CFCh): чтение и
      запись регистров конфигурации, поиск устройства по производителю и номеру, порт BAR0 и
      линия прерывания.
    note: Устройство задаётся адресом конфигурации Dev(шина, слот, функция) без смещения.
      Просматриваются шины 0..Buses - 1, слоты 0..31, функция 0 (QEMU кладёт устройства
      virtio на шину 0). Линию прерывания (регистр 3Ch) назначает BIOS.
*)
module KPci;

import Machine;

const
  Addr = 0CF8H;         (* порт адреса конфигурации *)
  Data = 0CFCH;         (* порт данных конфигурации *)
  Buses = 4;            (* просматриваемые шины *)
  Enable = 80000000H;   (* бит разрешения в адресе конфигурации *)

(*@ purpose: Адрес конфигурации устройства: шина bus, слот slot, функция fn, смещение 0.
    pre 20: (bus >= 0) & (bus < 256) & (slot >= 0) & (slot < 32) & (fn >= 0) & (fn < 8)
    modifies: -
    example: Dev(0, 3, 0) = 80001800H
*)
procedure Dev*(bus, slot, fn: integer): longint;
  var result: longint;
begin
  assert((bus >= 0) & (bus < 256) & (slot >= 0) & (slot < 32) & (fn >= 0) & (fn < 8), 20);
  result := Enable + long(bus) * 10000H + slot * 800H + fn * 100H;
  return result
end Dev;

(*@ purpose: Выставить в порт адреса регистр off устройства dev.
    pre 20: (off >= 0) & (off < 256) & (off mod 4 = 0)
    modifies: io
*)
procedure Select(dev: longint; off: integer);
begin
  assert((off >= 0) & (off < 256) & (off mod 4 = 0), 20);
  Machine.Out32(Addr, short(dev + off - 100000000H))
end Select;

(*@ purpose: Слово (32 бита, без знака) регистра конфигурации off устройства dev.
    pre 20: (off >= 0) & (off < 256) & (off mod 4 = 0)
    post 60: (result >= 0) & (result < 100000000H)
    modifies: io
    example: Read(Dev(0, 0, 0), 0) = 12378086H (i440FX у QEMU)
*)
procedure Read*(dev: longint; off: integer): longint;
  var result: longint;
begin
  assert((off >= 0) & (off < 256) & (off mod 4 = 0), 20);
  Select(dev, off);
  result := Machine.In32(Data);
  if result < 0 then result := result + 100000000H end;
  assert((result >= 0) & (result < 100000000H), 60);
  return result
end Read;

(*@ purpose: Записать слово v в регистр конфигурации off устройства dev.
    pre 20: (off >= 0) & (off < 256) & (off mod 4 = 0)
    pre 21: (v >= 0) & (v < 100000000H)
    modifies: io
    example: Write(dev, 4, 5) -- разрешить порты и захват шины
*)
procedure Write*(dev: longint; off: integer; v: longint);
  var w: longint;
begin
  assert((off >= 0) & (off < 256) & (off mod 4 = 0), 20);
  assert((v >= 0) & (v < 100000000H), 21);
  Select(dev, off);
  w := v;
  if w >= 80000000H then w := w - 100000000H end;
  Machine.Out32(Data, short(w))
end Write;

(*@ purpose: Найти устройство производителя vendor с номером id; dev -- его адрес
      конфигурации; ложь -- нет такого.
    pre 20: (vendor > 0) & (vendor < 0FFFFH) & (id >= 0) & (id <= 0FFFFH)
    modifies: dev, io
    example: Find(1AF4H, 1001H, dev) -- диск virtio
*)
procedure Find*(vendor, id: integer; var dev: longint): boolean;
  var bus, slot: integer; result: boolean; w: longint;
begin
  assert((vendor > 0) & (vendor < 0FFFFH) & (id >= 0) & (id <= 0FFFFH), 20);
  result := false; bus := 0; dev := 0;
  (*@ invariant -: на шинах до bus такого устройства нет
      variant: Buses - bus
  *)
  while ~result & (bus < Buses) do
    slot := 0;
    (*@ invariant -: в слотах до slot шины bus такого устройства нет
        variant: 32 - slot
    *)
    while ~result & (slot < 32) do
      w := Read(Dev(bus, slot, 0), 0);
      if w = long(id) * 10000H + vendor then result := true; dev := Dev(bus, slot, 0)
      else inc(slot)
      end
    end;
    inc(bus)
  end;
  return result
end Find;

(*@ purpose: Порт ввода-вывода из BAR0 устройства dev и разрешение портов и захвата шины;
      0 -- BAR0 не порты.
    post 60: (result >= 0) & (result < 10000H)
    modifies: io
    example: Io(dev) = 0C040H
*)
procedure Io*(dev: longint): integer;
  var result: integer; bar: longint;
begin
  bar := Read(dev, 10H); result := 0;
  if bar mod 2 = 1 then
    result := short(bar - bar mod 4) mod 10000H;
    Write(dev, 4, Read(dev, 4) mod 10000H div 8 * 8 + 5)
  end;
  assert((result >= 0) & (result < 10000H), 60);
  return result
end Io;

(*@ purpose: Число портов окна BAR0 устройства dev (проба: записать единицы, прочитать,
      вернуть прежнее значение); 0 -- BAR0 не порты.
    post 60: (result >= 0) & (result <= 10000H)
    modifies: io
    example: Ports(dev) = 64 у диска virtio QEMU
*)
procedure Ports*(dev: longint): integer;
  var result: integer; bar, probe: longint;
begin
  bar := Read(dev, 10H); result := 0;
  if bar mod 2 = 1 then
    Write(dev, 10H, 0FFFFFFFFH); probe := Read(dev, 10H); Write(dev, 10H, bar);
    probe := (probe - probe mod 4) mod 10000H;
    if probe # 0 then result := short(10000H - probe) end
  end;
  assert((result >= 0) & (result <= 10000H), 60);
  return result
end Ports;

(*@ purpose: Линия прерывания устройства dev (регистр 3Ch, назначает BIOS); -1 -- нет.
    post 60: (result >= -1) & (result < 16)
    modifies: io
    example: Irq(dev) = 11
*)
procedure Irq*(dev: longint): integer;
  var result: integer;
begin
  result := short(Read(dev, 3CH) mod 100H);
  if result >= 16 then result := -1 end;
  assert((result >= -1) & (result < 16), 60);
  return result
end Irq;

end KPci.
