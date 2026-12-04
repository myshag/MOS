(*@ module: Dev
    kind: system
    purpose: Устройство процесса-драйвера (docs/KERNEL.md, раздел 18): пускач закрепляет за
      процессом устройство PCI (слово "pci:VVVV:DDDD", KDev.Bind), и процесс сам ведёт его в
      кольце 3 -- порты устройства ему открыты (In, Out модуля Machine), прерывание
      приходит пробуждением. Io, Ports, Irq -- порты и линия устройства; Buffer -- память для
      DMA; Wait -- ждать прерывания; Ack -- снова разрешить линию, сняв прерывание у
      устройства.
    note: Буфер -- блок обменной кучи вида KXMem.Buffer: обменная куча отображена в ядре сама
      на себя и в процессах -- по тем же адресам, поэтому адрес буфера -- физический; при
      конце процесса ядро его освобождает (KXHeap.Reap). Wait держит задачу в KTask.Block, а
      процесс, все задачи которого ждут, спит в ядре в режиме устройства (KIdle.Device):
      прерывание будит его. Ядро запрещает линию при каждом прерывании, поэтому после
      обработки драйвер зовёт Ack. Без линии Wait сразу возвращается (драйвер опрашивает).
*)
module Dev;

import KIdle, KTask, KXHeap, KXMem, Machine;

const
  Device = 11; Pending = 12; Unmask = 13;   (* KCall.Device, Pending, Unmask *)
  Page = 4096;

(*@ purpose: Первый порт устройства процесса (0 -- устройства нет).
    post 60: (result >= 0) & (result < 10000H)
    modifies: io
    example: Io() = 0C040H
*)
procedure Io*(): integer;
  var result: integer; r: longint;
begin
  r := Machine.Syscall(Device, 0, 0, 0, 0); result := 0;
  if (r > 0) & (r < 10000H) then result := short(r) end;
  assert((result >= 0) & (result < 10000H), 60);
  return result
end Io;

(*@ purpose: Число портов устройства процесса (0 -- устройства нет).
    post 60: (result >= 0) & (result <= 10000H)
    modifies: io
    example: Ports() = 64
*)
procedure Ports*(): integer;
  var result: integer; r: longint;
begin
  r := Machine.Syscall(Device, 1, 0, 0, 0); result := 0;
  if (r > 0) & (r <= 10000H) then result := short(r) end;
  assert((result >= 0) & (result <= 10000H), 60);
  return result
end Ports;

(*@ purpose: Линия прерывания устройства процесса (-1 -- нет).
    post 60: (result >= -1) & (result < 16)
    modifies: io
    example: Irq() = 11
*)
procedure Irq*(): integer;
  var result: integer; r: longint;
begin
  r := Machine.Syscall(Device, 2, 0, 0, 0); result := -1;
  if (r >= 0) & (r < 16) then result := short(r) end;
  assert((result >= -1) & (result < 16), 60);
  return result
end Irq;

(*@ purpose: Обнулённый буфер для DMA из n байтов с начала страницы; адрес физический.
    pre 20: n > 0
    post 60: (result > 0) & (result mod Page = 0)
    modifies: память области
    example: q := Buffer(KVirtio.Bytes(io, 0))
*)
procedure Buffer*(n: longint): longint;
  var result: longint;
begin
  assert(n > 0, 20);
  KIdle.Enter;
  result := KXMem.New(n + Page, KXMem.Buffer, KXHeap.Mine());
  KIdle.Leave;
  result := (result + Page - 1) div Page * Page;
  Machine.Fill(result, n, 0);
  assert((result > 0) & (result mod Page = 0), 60);
  return result
end Buffer;

(*@ purpose: Ждать прерывания устройства (с прошлого Wait); без линии -- сразу вернуться.
    modifies: задачи, io
    example: while ~KVirtio.Done(q) do Dev.Wait; c := KVirtio.Cause(io); Dev.Ack end
*)
procedure Wait*;
  var n: longint;
begin
  n := Machine.Syscall(Pending, 0, 0, 0, 0);
  if n = 0 then
    KIdle.Device(1);
    (*@ invariant -: прерываний не было
        variant: -
    *)
    while n = 0 do KTask.Block(0, 0); n := Machine.Syscall(Pending, 0, 0, 0, 0) end;
    KIdle.Device(-1)
  end
end Wait;

(*@ purpose: Снова разрешить линию устройства (прерывание у устройства уже снято).
    modifies: io
    example: c := KVirtio.Cause(io); Ack
*)
procedure Ack*;
  var r: longint;
begin
  r := Machine.Syscall(Unmask, 0, 0, 0, 0)
end Ack;

end Dev.
