(*@ module: KNet
    kind: system
    purpose: Сетевая карта virtio (virtio-net по PCI, старый интерфейс; docs/KERNEL.md,
      раздел 17): адрес MAC, отправка кадра Ethernet и приём кадра с ожиданием.
    note: Устройство ищется при первом обращении (Present); возможностей драйвер не
      принимает, поэтому перед кадром -- заголовок virtio-net из Head = 10 байтов (нули при
      отправке). Очередь 0 -- приём: в ней всегда один буфер rx (описатель 0), устройство
      пишет в него кадр, длина -- в записи использованных; после приёма буфер выдаётся
      снова. Очередь 1 -- отправка: кадр копируется в tx и исполняется по одному
      (KVirtio.Wait). Кадры, пришедшие, пока буфера нет, устройство держит у себя. Адрес MAC
      -- настройки устройства (порты Config .. Config + 5), их QEMU даёт всегда. Прерывание
      только снимается (KVirtio.Cause) и будит процессор из hlt; ожидание приёма ограничено
      таймером. Буферы -- переменные модуля: память ядра отображена сама на себя.
*)
module KNet;

import KIdt, KPic, KPci, KTimer, KVirtio, Machine;

const
  Vendor = 1AF4H;       (* производитель virtio *)
  Id = 1000H;           (* номер сетевой карты virtio (legacy) *)
  Head = 10;            (* заголовок virtio-net перед кадром *)
  Frame* = 1514;        (* наибольший кадр Ethernet без контрольной суммы *)
  Mac* = 6;             (* байтов адреса MAC *)

var
  found, tried: boolean;   (* карта есть; поиск уже был *)
  io, irq: integer;        (* порты и линия прерывания *)
  count: longint;          (* прерываний карты *)
  rq, tq: KVirtio.Queue;   (* приём, отправка *)
  rx, tx: array Head + Frame of char;   (* буферы приёма и отправки *)

(*@ purpose: Прерывание карты: снять его у устройства и у контроллера.
    interrupt: линия карты (KPci.Irq), вектор KPic.Base + irq
    modifies: count, io
*)
procedure Isr;
  var c: integer;
begin
  c := KVirtio.Cause(io); inc(count);
  KPic.Done(irq)
end Isr;

(*@ purpose: Выдать устройству буфер приёма rx.
    modifies: rq, io
    example: Post после приёма кадра
*)
procedure Post;
begin
  KVirtio.Desc(rq, 0, Machine.Adr(rx), Head + Frame, KVirtio.Written, 0);
  KVirtio.Submit(rq, 0)
end Post;

(*@ purpose: Найти карту, запустить её, настроить очереди, прерывание и буфер приёма.
    modifies: found, tried, io, irq, rq, tq, io
*)
procedure Init;
  var dev: longint;
begin
  tried := true;
  found := KPci.Find(Vendor, Id, dev);
  if found then io := KPci.Io(dev); found := io > 0 end;
  if found then
    irq := KPci.Irq(dev);
    KVirtio.Start(io, 0);
    KVirtio.Setup(io, 0, rq); KVirtio.Setup(io, 1, tq);
    if irq >= 0 then
      KIdt.Set(KPic.Base + irq, Machine.ProcAdr(Isr), 0);
      KPic.Enable(irq);
      if irq >= 8 then KPic.Enable(2) end
    end;
    KVirtio.Ready(io);
    Post
  end
end Init;

(*@ purpose: Сетевая карта есть (при первом вызове -- найти и запустить её).
    modifies: found, tried, io, irq, rq, tq, io
    example: Present() -- истина, если QEMU запущен с -device virtio-net-pci
*)
procedure Present*(): boolean;
  var result: boolean;
begin
  if ~tried then Init end;
  result := found;
  return result
end Present;

(*@ purpose: Прерываний карты с запуска.
    post 60: result >= 0
    modifies: -
    example: Interrupts() > 0 после приёма
*)
procedure Interrupts*(): longint;
  var result: longint;
begin
  result := Machine.Get64(Machine.Adr(count));
  assert(result >= 0, 60);
  return result
end Interrupts;

(*@ purpose: Адрес MAC карты -- в m[0 .. Mac).
    pre 20: Present()
    pre 21: len(m) >= Mac
    modifies: m, io
    example: Address(m) -- 52:54:00:12:34:56 у первой карты QEMU
*)
procedure Address*(var m: array of char);
  var i: integer;
begin
  assert(Present(), 20);
  assert(len(m) >= Mac, 21);
  for i := 0 to Mac - 1 do m[i] := chr(Machine.In8(io + KVirtio.Config + i)) end
end Address;

(*@ purpose: Отправить кадр Ethernet f[0 .. n) (адреса, тип, данные); ждать, пока карта его
      заберёт.
    pre 20: Present()
    pre 21: (n >= 14) & (n <= Frame) & (n <= len(f))
    modifies: tx, tq, io
    example: Send(arp, 42)
*)
procedure Send*(f: array of char; n: integer);
  var i: integer;
begin
  assert(Present(), 20);
  assert((n >= 14) & (n <= Frame) & (n <= len(f)), 21);
  for i := 0 to Head - 1 do tx[i] := 0X end;
  for i := 0 to n - 1 do tx[Head + i] := f[i] end;
  KVirtio.Desc(tq, 0, Machine.Adr(tx), Head + n, 0, 0);
  KVirtio.Submit(tq, 0);
  KVirtio.Wait(tq)
end Send;

(*@ purpose: Принять кадр в f (не больше len(f) байтов) не дольше ms миллисекунд; результат --
      длина кадра, 0 -- кадра не было. Прерывания должны быть разрешены.
    pre 20: Present() & (ms >= 0)
    post 60: (result >= 0) & (result <= len(f))
    modifies: f, rx, rq, io
    example: n := Receive(f, 1000)
*)
procedure Receive*(var f: array of char; ms: integer): integer;
  var result, i, n: integer; stop: longint; got: boolean;
begin
  assert(Present() & (ms >= 0), 20);
  stop := KTimer.Now() + ms; got := KVirtio.Done(rq);
  (*@ invariant -: кадра ещё нет, время не вышло
      variant: stop - KTimer.Now()
  *)
  while ~got & (KTimer.Now() < stop) do Machine.Hlt; got := KVirtio.Done(rq) end;
  result := 0;
  if got then
    n := KVirtio.Length(rq) - Head;
    if n > len(f) then n := len(f) end;
    for i := 0 to n - 1 do f[i] := rx[Head + i] end;
    if n > 0 then result := n end;
    Post
  end;
  assert((result >= 0) & (result <= len(f)), 60);
  return result
end Receive;

end KNet.
