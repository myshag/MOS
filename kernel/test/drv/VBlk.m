(*@ module: VBlk
    kind: system
    purpose: Драйвер диска virtio (virtio-blk по PCI, старый интерфейс) в процессе кольца 3
      (docs/KERNEL.md, раздел 18): то же, что KBlk ядра, но порты открыты процессу, память
      очереди и запросов -- буферы обменной кучи (Dev.Buffer, адреса физические), а
      исполнения запроса процесс ждёт прерыванием (Dev.Wait), не занимая процессор.
    note: Устройство даёт пускач (слово "pci:1af4:1001"); оно запускается при первом
      обращении (Present). Буфер req: заголовок запроса (вид, 0, сектор) с 0, байт состояния
      с Status, данные сектора с Sector. Запросы исполняются по одному.
*)
module VBlk;

import Dev, KVirtio, Machine;

const
  Sector* = 512;        (* байтов в секторе *)
  Status = 16;          (* байт состояния в буфере запроса *)
  In = 0; Out = 1;      (* виды запроса: чтение, запись *)

var
  found, tried: boolean;   (* диск есть; запуск уже был *)
  io: integer;             (* порты диска *)
  q: KVirtio.Queue;
  req: longint;            (* буфер запроса: заголовок, состояние, сектор *)

(*@ purpose: Запустить диск процесса: очередь 0 и буфер запроса в обменной куче, линия
      прерывания разрешена.
    modifies: found, tried, io, q, req, память области, io
*)
procedure Init;
begin
  tried := true; io := Dev.Io(); found := io > 0;
  if found then
    KVirtio.Start(io, 0);
    KVirtio.Place(io, 0, Dev.Buffer(KVirtio.Bytes(io, 0)), q);
    KVirtio.Ready(io);
    req := Dev.Buffer(2 * Sector);
    Dev.Ack
  end
end Init;

(*@ purpose: Диск у процесса есть (при первом вызове -- запустить его).
    modifies: found, tried, io, q, req, память области, io
    example: Present() -- истина, если пускач дал процессу диск
*)
procedure Present*(): boolean;
  var result: boolean;
begin
  if ~tried then Init end;
  result := found;
  return result
end Present;

(*@ purpose: Размер диска в секторах (настройки устройства).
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

(*@ purpose: Исполнить запрос вида kind сектора s с данными в буфере запроса; ждать
      прерываний, пока устройство его не исполнит; истина -- успех.
    pre 20: Present() & (s >= 0) & (s < Size())
    modifies: q, буфер запроса, io
*)
procedure Request(kind: integer; s: longint): boolean;
  var result: boolean; flags, c: integer;
begin
  assert(Present() & (s >= 0) & (s < Size()), 20);
  Machine.Put64(req, kind); Machine.Put64(req + 8, s); Machine.Put8(req + Status, 0FFH);
  if kind = In then flags := KVirtio.Next + KVirtio.Written else flags := KVirtio.Next end;
  KVirtio.Desc(q, 0, req, 16, KVirtio.Next, 1);
  KVirtio.Desc(q, 1, req + Sector, Sector, flags, 2);
  KVirtio.Desc(q, 2, req + Status, 1, KVirtio.Written, 0);
  KVirtio.Submit(q, 0);
  (*@ invariant -: запрос ещё не исполнен
      variant: -
  *)
  while ~KVirtio.Done(q) do Dev.Wait; c := KVirtio.Cause(io); Dev.Ack end;
  result := Machine.Get8(req + Status) = 0;
  return result
end Request;

(*@ purpose: Прочитать сектор s в buf[0..Sector); ложь -- ошибка устройства.
    pre 20: Present() & (s >= 0) & (s < Size())
    pre 21: len(buf) >= Sector
    modifies: buf, q, буфер запроса, io
    example: Read(0, buf) -- первый сектор
*)
procedure Read*(s: longint; var buf: array of char): boolean;
  var result: boolean;
begin
  assert(Present() & (s >= 0) & (s < Size()), 20);
  assert(len(buf) >= Sector, 21);
  result := Request(In, s);
  Machine.Copy(req + Sector, Machine.Adr(buf), Sector);
  return result
end Read;

(*@ purpose: Записать buf[0..Sector) в сектор s; ложь -- ошибка устройства.
    pre 20: Present() & (s >= 0) & (s < Size())
    pre 21: len(buf) >= Sector
    modifies: q, буфер запроса, io, диск
    example: Write(1, buf)
*)
procedure Write*(s: longint; var buf: array of char): boolean;
  var result: boolean;
begin
  assert(Present() & (s >= 0) & (s < Size()), 20);
  assert(len(buf) >= Sector, 21);
  Machine.Copy(Machine.Adr(buf), req + Sector, Sector);
  result := Request(Out, s);
  return result
end Write;

end VBlk.
