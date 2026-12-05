(*@ module: Dev
    kind: system
    purpose: Устройства процесса-драйвера (docs/KERNEL.md, раздел 18): пускач закрепляет за
      процессом устройства PCI (слова "pci:VVVV:DDDD", KDev.Bind; номера 0, 1, ... -- по
      порядку слов), и процесс сам ведёт их в кольце 3 -- порты устройств ему открыты (In, Out
      модуля Machine), прерывание приходит пробуждением. Count -- число устройств; Io,
      Ports, Irq -- порты и линия устройства k; Buffer -- память для DMA; Wait -- ждать
      прерывания устройства k; Ack -- разрешить ему снова просить прерывания, сняв
      прерывание у устройства. Config -- слово конфигурации PCI устройства; Bar, BarSize --
      окно памяти BAR (регистры устройства virtio 1.0 и других: ядро отображает их в
      пространство процесса без кэша).
    note: Буфер -- блок обменной кучи вида KXMem.Buffer: обменная куча отображена в ядре сама
      на себя и в процессах -- по тем же адресам, поэтому адрес буфера -- физический; при
      конце процесса ядро его освобождает (KXHeap.Reap), сначала остановив устройства
      процесса. Если есть IOMMU (docs/KERNEL.md, раздел 19), устройство видит только буферы,
      отданные ему вызовом Grant: Buffer зовёт его сам. Wait держит задачу в KTask.Block, а
      процесс, все задачи которого ждут, спит в ядре в режиме устройства (KIdle.Device):
      прерывание будит его. При каждом прерывании ядро велит устройству молчать (линия
      может быть общей), поэтому после обработки драйвер зовёт Ack. Без линии Wait сразу
      возвращается (драйвер опрашивает).
*)
module Dev;

import KIdle, KTask, KXHeap, KXMem, Machine;

const
  Device = 11; Pending = 12; Unmask = 13; Grant = 14;   (* KCall.Device .. Grant *)
  Page = 4096;

(*@ purpose: Число устройств процесса.
    post 60: result >= 0
    modifies: io
    example: Count() = 2 -- два слова "pci:..." у процесса
*)
procedure Count*(): integer;
  var result: integer; r: longint;
begin
  r := Machine.Syscall(Device, 3, 0, 0, 0); result := 0;
  if (r > 0) & (r < 10000H) then result := short(r) end;
  assert(result >= 0, 60);
  return result
end Count;

(*@ purpose: Первый порт устройства k процесса (0 -- устройства нет).
    pre 20: k >= 0
    post 60: (result >= 0) & (result < 10000H)
    modifies: io
    example: Io(0) = 0C040H
*)
procedure Io*(k: integer): integer;
  var result: integer; r: longint;
begin
  assert(k >= 0, 20);
  r := Machine.Syscall(Device, 0, k, 0, 0); result := 0;
  if (r > 0) & (r < 10000H) then result := short(r) end;
  assert((result >= 0) & (result < 10000H), 60);
  return result
end Io;

(*@ purpose: Число портов устройства k процесса (0 -- устройства нет).
    pre 20: k >= 0
    post 60: (result >= 0) & (result <= 10000H)
    modifies: io
    example: Ports(0) = 64
*)
procedure Ports*(k: integer): integer;
  var result: integer; r: longint;
begin
  assert(k >= 0, 20);
  r := Machine.Syscall(Device, 1, k, 0, 0); result := 0;
  if (r > 0) & (r <= 10000H) then result := short(r) end;
  assert((result >= 0) & (result <= 10000H), 60);
  return result
end Ports;

(*@ purpose: Линия прерывания устройства k процесса (-1 -- нет: драйвер опрашивает).
    pre 20: k >= 0
    post 60: (result >= -1) & (result < 16)
    modifies: io
    example: Irq(0) = 11
*)
procedure Irq*(k: integer): integer;
  var result: integer; r: longint;
begin
  assert(k >= 0, 20);
  r := Machine.Syscall(Device, 2, k, 0, 0); result := -1;
  if (r >= 0) & (r < 16) then result := short(r) end;
  assert((result >= -1) & (result < 16), 60);
  return result
end Irq;

(*@ purpose: Слово конфигурации PCI устройства k по смещению off (-1 -- устройства нет).
    pre 20: (k >= 0) & (off >= 0) & (off < 256) & (off mod 4 = 0)
    post 60: (result >= -1) & (result < 100000000H)
    modifies: io
    example: Config(0, 0) = 10421AF4H -- диск virtio 1.0
*)
procedure Config*(k: integer; off: integer): longint;
  var result: longint;
begin
  assert((k >= 0) & (off >= 0) & (off < 256) & (off mod 4 = 0), 20);
  result := Machine.Syscall(Device, 4, k, off, 0);
  if (result < -1) or (result >= 100000000H) then result := -1 end;
  assert((result >= -1) & (result < 100000000H), 60);
  return result
end Config;

(*@ purpose: Адрес в процессе окна памяти BAR номер i устройства k (0 -- BAR не память или
      устройства нет).
    pre 20: (k >= 0) & (i >= 0) & (i < 6)
    post 60: result >= 0
    modifies: io
    example: Bar(0, 4) = 78000000H
*)
procedure Bar*(k, i: integer): longint;
  var result: longint;
begin
  assert((k >= 0) & (i >= 0) & (i < 6), 20);
  result := Machine.Syscall(Device, 5, k, i, 0);
  if result < 0 then result := 0 end;
  assert(result >= 0, 60);
  return result
end Bar;

(*@ purpose: Байтов в окне памяти BAR номер i устройства k (0 -- нет окна).
    pre 20: (k >= 0) & (i >= 0) & (i < 6)
    post 60: result >= 0
    modifies: io
    example: BarSize(0, 4) = 4000H
*)
procedure BarSize*(k, i: integer): longint;
  var result: longint;
begin
  assert((k >= 0) & (i >= 0) & (i < 6), 20);
  result := Machine.Syscall(Device, 6, k, i, 0);
  if result < 0 then result := 0 end;
  assert(result >= 0, 60);
  return result
end BarSize;

(*@ purpose: Обнулённый буфер для DMA из n байтов (округлённых до страниц) с начала страницы;
      адрес физический. Буфер отдан устройствам процесса (Grant).
    pre 20: n > 0
    post 60: (result > 0) & (result mod Page = 0)
    modifies: память области, таблицы IOMMU
    example: q := Buffer(KVirtio.Bytes(io, 0))
*)
procedure Buffer*(n: longint): longint;
  var result, b, r: longint;
begin
  assert(n > 0, 20);
  n := (n + Page - 1) div Page * Page;
  KIdle.Enter;
  b := KXMem.New(n + Page, KXMem.Buffer, KXHeap.Mine());
  KIdle.Leave;
  result := (b + Page - 1) div Page * Page;
  Machine.Fill(result, n, 0);
  r := Machine.Syscall(Grant, b, 0, 0, 0);
  assert((result > 0) & (result mod Page = 0), 60);
  return result
end Buffer;

(*@ purpose: Ждать прерывания устройства k (с прошлого Wait); без линии -- сразу вернуться.
    pre 20: k >= 0
    modifies: задачи, io
    example: while ~KVirtio.Done(q) do Dev.Wait(0); c := KVirtio.Cause(io); Dev.Ack(0) end
*)
procedure Wait*(k: integer);
  var n: longint;
begin
  assert(k >= 0, 20);
  n := Machine.Syscall(Pending, k, 0, 0, 0);
  if n = 0 then
    KIdle.Device(1);
    (*@ invariant -: прерываний не было
        variant: -
    *)
    while n = 0 do KTask.Block(0, 0); n := Machine.Syscall(Pending, k, 0, 0, 0) end;
    KIdle.Device(-1)
  end
end Wait;

(*@ purpose: Устройству k снова можно просить прерывания (прерывание у устройства уже снято).
    pre 20: k >= 0
    modifies: io
    example: c := KVirtio.Cause(io); Ack(0)
*)
procedure Ack*(k: integer);
  var r: longint;
begin
  assert(k >= 0, 20);
  r := Machine.Syscall(Unmask, k, 0, 0, 0)
end Ack;

end Dev.
