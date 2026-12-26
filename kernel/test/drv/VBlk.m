(*@ module: VBlk
    kind: system
    purpose: Драйвер дисков virtio (virtio-blk по PCI, старый интерфейс) в процессе кольца 3
      (docs/KERNEL.md, раздел 18): то же, что KBlk ядра, но для всех дисков процесса (Units),
      порты открыты процессу, память очередей и запросов -- буферы обменной кучи (Dev.Buffer,
      адреса физические), а исполнения запроса процесс ждёт прерыванием (Dev.Wait), не
      занимая процессор.
    note: Диски дают процессу слова пускача "pci:1af4:1001" (диск u -- устройство u процесса);
      они запускаются при первом обращении (Units). Буфер req[u]: заголовок запроса (вид, 0,
      сектор) с 0, байт состояния с Status, данные сектора с Sector. Запросы к диску
      исполняются по одному.
*)
module VBlk;

import Dev, KVirtio, Machine;

const
  Sector* = 512;        (* байтов в секторе *)
  Max* = 8;             (* дисков у процесса *)
  Status = 16;          (* байт состояния в буфере запроса *)
  In = 0; Out = 1;      (* виды запроса: чтение, запись *)

var
  tried: boolean;                  (* запуск уже был *)
  units: integer;                  (* дисков *)
  io: array Max of integer;        (* порты дисков *)
  q: array Max of KVirtio.Queue;
  req: array Max of longint;       (* буферы запросов: заголовок, состояние, сектор *)

(*@ purpose: Запустить диски процесса: у каждого очередь 0 и буфер запроса в обменной куче,
      прерывания разрешены.
    modifies: tried, units, io, q, req, память области, io
*)
procedure Init;
  var u: integer;
begin
  tried := true; units := Dev.Count();
  if units > Max then units := Max end;
  for u := 0 to units - 1 do
    io[u] := Dev.Io(u);
    KVirtio.Start(io[u], 0);
    KVirtio.Place(io[u], 0, Dev.Buffer(KVirtio.Bytes(io[u], 0)), q[u]);
    KVirtio.Ready(io[u]);
    req[u] := Dev.Buffer(2 * Sector);
    Dev.Ack(u)
  end
end Init;

(*@ purpose: Дисков у процесса (при первом вызове -- запустить их).
    post 60: (result >= 0) & (result <= Max)
    modifies: tried, units, io, q, req, память области, io
    example: Units() = 2 -- два слова "pci:1af4:1001" у процесса
*)
procedure Units*(): integer;
  var result: integer;
begin
  if ~tried then Init end;
  result := units;
  assert((result >= 0) & (result <= Max), 60);
  return result
end Units;

(*@ purpose: Размер диска u в секторах (настройки устройства).
    pre 20: (u >= 0) & (u < Units())
    post 60: result >= 0
    modifies: io
    example: Size(0) = 2048 у диска в 1 МиБ
*)
procedure Size*(u: integer): longint;
  var result, lo: longint;
begin
  assert((u >= 0) & (u < Units()), 20);
  lo := Machine.In32(io[u] + KVirtio.Config);
  if lo < 0 then lo := lo + 100000000H end;
  result := long(Machine.In32(io[u] + KVirtio.Config + 4)) * 100000000H + lo;
  assert(result >= 0, 60);
  return result
end Size;

(*@ purpose: Исполнить запрос вида kind сектора s диска u с данными в его буфере запроса;
      ждать прерываний, пока устройство его не исполнит; истина -- успех.
    pre 20: (u >= 0) & (u < Units()) & (s >= 0) & (s < Size(u))
    modifies: q, буфер запроса, io
*)
procedure Request(u, kind: integer; s: longint): boolean;
  var result: boolean; flags, c: integer; r: longint;
begin
  assert((u >= 0) & (u < Units()) & (s >= 0) & (s < Size(u)), 20);
  r := req[u];
  Machine.Put64(r, kind); Machine.Put64(r + 8, s); Machine.Put8(r + Status, 0FFH);
  if kind = In then flags := KVirtio.Next + KVirtio.Written else flags := KVirtio.Next end;
  KVirtio.Desc(q[u], 0, r, 16, KVirtio.Next, 1);
  KVirtio.Desc(q[u], 1, r + Sector, Sector, flags, 2);
  KVirtio.Desc(q[u], 2, r + Status, 1, KVirtio.Written, 0);
  KVirtio.Submit(q[u], 0);
  (*@ invariant -: запрос ещё не исполнен
      variant: -
  *)
  while ~KVirtio.Done(q[u]) do Dev.Wait(u); c := KVirtio.Cause(io[u]); Dev.Ack(u) end;
  result := Machine.Get8(r + Status) = 0;
  return result
end Request;

(*@ purpose: Прочитать сектор s диска u в buf[0..Sector); ложь -- ошибка устройства.
    pre 20: (u >= 0) & (u < Units()) & (s >= 0) & (s < Size(u))
    pre 21: len(buf) >= Sector
    modifies: buf, q, буфер запроса, io
    example: Read(0, 0, buf) -- первый сектор первого диска
*)
procedure Read*(u: integer; s: longint; var buf: array of char): boolean;
  var result: boolean;
begin
  assert((u >= 0) & (u < Units()) & (s >= 0) & (s < Size(u)), 20);
  assert(len(buf) >= Sector, 21);
  result := Request(u, In, s);
  Machine.Copy(req[u] + Sector, Machine.Adr(buf), Sector);
  return result
end Read;

(*@ purpose: Записать buf[0..Sector) в сектор s диска u; ложь -- ошибка устройства.
    pre 20: (u >= 0) & (u < Units()) & (s >= 0) & (s < Size(u))
    pre 21: len(buf) >= Sector
    modifies: q, буфер запроса, io, диск
    example: Write(0, 1, buf)
*)
procedure Write*(u: integer; s: longint; var buf: array of char): boolean;
  var result: boolean;
begin
  assert((u >= 0) & (u < Units()) & (s >= 0) & (s < Size(u)), 20);
  assert(len(buf) >= Sector, 21);
  Machine.Copy(Machine.Adr(buf), req[u] + Sector, Sector);
  result := Request(u, Out, s);
  return result
end Write;

end VBlk.
