(*@ module: KPci
    kind: system
    purpose: Шина PCI через порты конфигурации (механизм 1, порты CF8h и CFCh): чтение и
      запись регистров конфигурации, поиск устройства по производителю и номеру, порт BAR0,
      окна памяти BAR (Bar) и линия прерывания.
    note: Устройство задаётся адресом конфигурации Dev(шина, слот, функция) без смещения.
      Просматриваются шины 0..Buses - 1, слоты 0..31, функция 0 (QEMU кладёт устройства
      virtio на шину 0). Линию прерывания (регистр 3Ch) назначает BIOS. Устройство PCI 2.3
      умеет само молчать на линии (бит DisINTx = 400h регистра команд, Quiet) и говорит, что
      просит прерывания (бит 8 = 8 << 16 регистра состояния, Asks): так ядро делит линию между
      устройствами процессов-драйверов (KDev). Обработчик прерывания, который обращается к
      конфигурации, сохраняет порт адреса (Mark, Back): прерванный код мог выставить его.
*)
module KPci;

import Machine;

const
  Addr = 0CF8H;         (* порт адреса конфигурации *)
  Data = 0CFCH;         (* порт данных конфигурации *)
  Buses = 4;            (* просматриваемые шины *)
  Enable = 80000000H;   (* бит разрешения в адресе конфигурации *)
  Mute = 400H;          (* бит DisINTx регистра команд *)
  Asking = 80000H;      (* бит Interrupt Status регистра состояния (слово 4) *)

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

(*@ purpose: Найти следующее за dev устройство производителя vendor с номером id (dev = 0 --
      с начала, иначе адрес конфигурации прошлого найденного); dev -- его адрес конфигурации;
      ложь -- больше нет.
    pre 20: (vendor > 0) & (vendor < 0FFFFH) & (id >= 0) & (id <= 0FFFFH)
    pre 21: (dev = 0) or (dev >= Enable)
    modifies: dev, io
    example: dev := 0; while After(1AF4H, 1001H, dev) do ... end -- все диски virtio
*)
procedure After*(vendor, id: integer; var dev: longint): boolean;
  var bus, slot: integer; result: boolean; at: longint;
begin
  assert((vendor > 0) & (vendor < 0FFFFH) & (id >= 0) & (id <= 0FFFFH), 20);
  assert((dev = 0) or (dev >= Enable), 21);
  result := false; bus := 0; at := dev; dev := 0;
  (*@ invariant -: на шинах до bus подходящего устройства после at нет
      variant: Buses - bus
  *)
  while ~result & (bus < Buses) do
    slot := 0;
    (*@ invariant -: в слотах до slot шины bus подходящего устройства после at нет
        variant: 32 - slot
    *)
    while ~result & (slot < 32) do
      result := (Dev(bus, slot, 0) > at)
        & (Read(Dev(bus, slot, 0), 0) = long(id) * 10000H + vendor);
      if result then dev := Dev(bus, slot, 0) else inc(slot) end
    end;
    inc(bus)
  end;
  return result
end After;

(*@ purpose: Найти устройство производителя vendor с номером id; dev -- его адрес
      конфигурации; ложь -- нет такого.
    pre 20: (vendor > 0) & (vendor < 0FFFFH) & (id >= 0) & (id <= 0FFFFH)
    modifies: dev, io
    example: Find(1AF4H, 1001H, dev) -- диск virtio
*)
procedure Find*(vendor, id: integer; var dev: longint): boolean;
  var result: boolean;
begin
  assert((vendor > 0) & (vendor < 0FFFFH) & (id >= 0) & (id <= 0FFFFH), 20);
  dev := 0; result := After(vendor, id, dev);
  return result
end Find;

(*@ purpose: Разрешить устройству dev порты, память и захват шины (биты 0--2 регистра
      команд; прочие, и DisINTx, остаются).
    modifies: io
    example: Decode(dev)
*)
procedure Decode*(dev: longint);
  var c: longint;
begin
  c := Read(dev, 4) mod 10000H;
  Write(dev, 4, c - c mod 8 + 7)
end Decode;

(*@ purpose: Порт ввода-вывода из BAR0 устройства dev и разрешение портов, памяти и захвата
      шины (Decode); 0 -- BAR0 не порты.
    post 60: (result >= 0) & (result < 10000H)
    modifies: io
    example: Io(dev) = 0C040H
*)
procedure Io*(dev: longint): integer;
  var result: integer; bar: longint;
begin
  bar := Read(dev, 10H); result := 0;
  if bar mod 2 = 1 then result := short(bar - bar mod 4) mod 10000H; Decode(dev) end;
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

(*@ purpose: Окно памяти BAR номер i устройства dev: адрес adr и байтов bytes (проба
      единицами при запрещённом декодировании); bytes = 0 -- BAR не память, пуст или больше
      4 ГиБ. Результат -- регистров BAR, которые он занимает: 2 у 64-битного, иначе 1.
    pre 20: (i >= 0) & (i < 6)
    post 60: (result = 1) or (result = 2)
    modifies: adr, bytes, io
    example: Bar(dev, 4, adr, n) = 2, n = 4000H у virtio 1.0 в QEMU
*)
procedure Bar*(dev: longint; i: integer; var adr, bytes: longint): integer;
  var result, off: integer; lo, hi, mask, c: longint;
begin
  assert((i >= 0) & (i < 6), 20);
  off := 10H + 4 * i; lo := Read(dev, off); result := 1; adr := 0; bytes := 0; hi := 0;
  if (lo mod 2 = 0) & (lo div 2 mod 4 = 2) & (i < 5) then
    result := 2; hi := Read(dev, off + 4)
  end;
  if lo mod 2 = 0 then
    c := Read(dev, 4) mod 10000H; Write(dev, 4, c - c mod 4);
    Write(dev, off, 0FFFFFFFFH); mask := Read(dev, off); Write(dev, off, lo);
    Write(dev, 4, c);
    mask := mask - mask mod 16;
    if mask # 0 then
      bytes := 100000000H - mask; adr := hi * 100000000H + lo - lo mod 16
    end;
    if adr = 0 then bytes := 0 end
  end;
  assert((result = 1) or (result = 2), 60);
  return result
end Bar;

(*@ purpose: Устройство dev молчит на линии прерывания (on) или снова может просить (~on);
      порты, захват шины и прочие биты команд остаются.
    modifies: io
    example: Quiet(dev, true) в обработчике прерывания
*)
procedure Quiet*(dev: longint; on: boolean);
  var c: longint;
begin
  c := Read(dev, 4) mod 10000H;
  if on & (c div Mute mod 2 = 0) then Write(dev, 4, c + Mute)
  elsif ~on & (c div Mute mod 2 = 1) then Write(dev, 4, c - Mute)
  end
end Quiet;

(*@ purpose: Устройство умеет молчать на линии (бит DisINTx пишется); устройство остаётся
      молчащим.
    modifies: io
    example: Mutes(dev) -- истина у устройств QEMU
*)
procedure Mutes*(dev: longint): boolean;
  var result: boolean;
begin
  Quiet(dev, true);
  result := Read(dev, 4) div Mute mod 2 = 1;
  return result
end Mutes;

(*@ purpose: Устройство dev просит прерывания (бит состояния Interrupt Status).
    modifies: io
    example: if Asks(dev) then ... end в обработчике общей линии
*)
procedure Asks*(dev: longint): boolean;
  var result: boolean;
begin
  result := Read(dev, 4) div Asking mod 2 = 1;
  return result
end Asks;

(*@ purpose: Остановить устройство dev: ни портов, ни памяти, ни захвата шины (DMA), молчать
      на линии.
    modifies: io
    example: Stop(dev) -- драйвер устройства кончился
*)
procedure Stop*(dev: longint);
begin
  Write(dev, 4, Mute)
end Stop;

(*@ purpose: Порт адреса конфигурации сейчас (сохранить в обработчике прерывания).
    modifies: io
    example: a := Mark(); ...; Back(a)
*)
procedure Mark*(): integer;
  var result: integer;
begin
  result := Machine.In32(Addr);
  return result
end Mark;

(*@ purpose: Вернуть порт адреса конфигурации a (Mark).
    modifies: io
    example: Back(a) в конце обработчика
*)
procedure Back*(a: integer);
begin
  Machine.Out32(Addr, a)
end Back;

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
