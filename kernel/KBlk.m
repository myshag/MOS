(*@ module: KBlk
    kind: system
    purpose: Диск virtio (virtio-blk по PCI, старый интерфейс): размер в секторах, чтение и
      запись сектора по 512 байтов.
    note: Устройство ищется при первом обращении (Present). Запрос -- цепочка из трёх
      описателей: заголовок (вид, 0, номер сектора), буфер, байт состояния. Запросы
      исполняются по одному; задача ждёт исполнения, не отдавая процессор другим (KVirtio.Wait).
      Прерывание диска только снимается (KVirtio.Cause) и будит процессор из hlt.
*)
module KBlk;

import KIdt, KPic, KPci, KVirtio, Machine;

const
  Sector* = 512;        (* байтов в секторе *)
  Vendor* = 1AF4H;      (* производитель virtio *)
  Id* = 1001H;          (* номер диска virtio (legacy) *)
  In = 0; Out = 1;      (* виды запроса: чтение, запись *)

var
  found, tried: boolean;   (* диск есть; поиск уже был *)
  io, irq: integer;        (* порты и линия прерывания диска *)
  count: longint;          (* прерываний диска *)
  q: KVirtio.Queue;
  head: array 2 of longint;   (* заголовок запроса: вид (младшие 4 байта), сектор *)
  status: array 1 of longint; (* байт состояния запроса *)

(*@ purpose: Прерывание диска: снять его у устройства и у контроллера.
    interrupt: линия диска (KPci.Irq), вектор KPic.Base + irq
    modifies: count, io
*)
procedure Isr;
  var c: integer;
begin
  c := KVirtio.Cause(io); inc(count);
  KPic.Done(irq)
end Isr;

(*@ purpose: Найти диск, запустить его, настроить очередь 0 и прерывание.
    modifies: found, tried, io, irq, q, io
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
    KVirtio.Setup(io, 0, q);
    if irq >= 0 then
      KIdt.Set(KPic.Base + irq, Machine.ProcAdr(Isr), 0);
      KPic.Enable(irq);
      if irq >= 8 then KPic.Enable(2) end
    end;
    KVirtio.Ready(io)
  end
end Init;

(*@ purpose: Диск есть (при первом вызове -- найти и запустить его).
    modifies: found, tried, io, irq, q, io
    example: Present() -- истина, если QEMU запущен с -device virtio-blk-pci
*)
procedure Present*(): boolean;
  var result: boolean;
begin
  if ~tried then Init end;
  result := found;
  return result
end Present;

(*@ purpose: Прерываний диска с запуска.
    post 60: result >= 0
    modifies: -
    example: Interrupts() > 0 после первого Read
*)
procedure Interrupts*(): longint;
  var result: longint;
begin
  result := Machine.Get64(Machine.Adr(count));
  assert(result >= 0, 60);
  return result
end Interrupts;

(*@ purpose: Размер диска в секторах.
    pre 20: Present()
    post 60: result >= 0
    modifies: io
    example: Size() = 2048 у диска в 1 МиБ
*)
procedure Size*(): longint;
  var result, lo: longint;
begin
  assert(Present(), 20);
  lo := Machine.In32(io + KVirtio.Config);
  if lo < 0 then lo := lo + 100000000H end;
  result := long(Machine.In32(io + KVirtio.Config + 4)) * 100000000H + lo;
  assert(result >= 0, 60);
  return result
end Size;

(*@ purpose: Исполнить запрос вида kind сектора s с буфером по адресу adr; истина --
      устройство ответило успехом.
    pre 20: Present() & (s >= 0) & (s < Size())
    modifies: q, head, status, io, память по adr (при чтении)
*)
procedure Request(kind: integer; s, adr: longint): boolean;
  var result: boolean; flags: integer;
begin
  assert(Present() & (s >= 0) & (s < Size()), 20);
  head[0] := kind; head[1] := s; status[0] := 0FFH;
  if kind = In then flags := KVirtio.Next + KVirtio.Written else flags := KVirtio.Next end;
  KVirtio.Desc(q, 0, Machine.Adr(head), 16, KVirtio.Next, 1);
  KVirtio.Desc(q, 1, adr, Sector, flags, 2);
  KVirtio.Desc(q, 2, Machine.Adr(status), 1, KVirtio.Written, 0);
  KVirtio.Submit(q, 0);
  KVirtio.Wait(q);
  result := status[0] mod 100H = 0;
  return result
end Request;

(*@ purpose: Прочитать сектор s в buf[0..Sector); ложь -- ошибка устройства.
    pre 20: Present() & (s >= 0) & (s < Size())
    pre 21: len(buf) >= Sector
    modifies: buf, q, head, status, io
    example: Read(0, buf) -- первый сектор
*)
procedure Read*(s: longint; var buf: array of char): boolean;
  var result: boolean;
begin
  assert(Present() & (s >= 0) & (s < Size()), 20);
  assert(len(buf) >= Sector, 21);
  result := Request(In, s, Machine.Adr(buf));
  return result
end Read;

(*@ purpose: Записать buf[0..Sector) в сектор s; ложь -- ошибка устройства.
    pre 20: Present() & (s >= 0) & (s < Size())
    pre 21: len(buf) >= Sector
    modifies: q, head, status, io, диск
    example: Write(1, buf)
*)
procedure Write*(s: longint; var buf: array of char): boolean;
  var result: boolean;
begin
  assert(Present() & (s >= 0) & (s < Size()), 20);
  assert(len(buf) >= Sector, 21);
  result := Request(Out, s, Machine.Adr(buf));
  return result
end Write;

end KBlk.
