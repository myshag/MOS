(*@ module: MBlk
    kind: system
    purpose: Драйвер дисков virtio 1.0 (virtio-blk по PCI, современный интерфейс: регистры в
      памяти BAR) в процессе кольца 3 (docs/KERNEL.md, раздел 19): то же, что VBlk, но через
      Virtio1; с IOMMU диск видит в DMA только буферы драйвера (Dev.Buffer). Probe проверяет
      это: запрос чтения в буфер, не отданный устройству.
    note: Диски дают процессу слова пускача "pci:1af4:1042" (диск u -- устройство u процесса);
      они запускаются при первом обращении (Units). Буфер req[u]: заголовок запроса (вид, 0,
      сектор) с 0, байт состояния с Status, данные сектора с Sector. Запросы к диску
      исполняются по одному. Сломанный диск (Virtio1.Broken) больше не работает.
*)
module MBlk;

import Dev, KIdle, KVirtio, KXHeap, KXMem, Machine, Virtio1;

const
  Sector* = 512;        (* байтов в секторе *)
  Max* = 8;             (* дисков у процесса *)
  Status = 16;          (* байт состояния в буфере запроса *)
  In = 0; Out = 1;      (* виды запроса: чтение, запись *)
  Ok* = 0; Failed* = 1; Broken* = 3;   (* исходы запроса *)
  Page = 4096;
  Fill = 41H;           (* "A" -- байт жертвы Probe *)

var
  tried: boolean;                    (* запуск уже был *)
  units: integer;                    (* дисков *)
  dev: array Max of Virtio1.Device;
  live: array Max of boolean;        (* диск запущен и не сломан *)
  q: array Max of KVirtio.Queue;
  req: array Max of longint;         (* буферы запросов: заголовок, состояние, сектор *)

(*@ purpose: Запустить диски процесса: структуры virtio 1.0, очередь 0 и буфер запроса в
      буферах DMA, прерывания разрешены.
    modifies: tried, units, dev, live, q, req, память области, таблицы IOMMU, io
*)
procedure Init;
  var u: integer;
begin
  tried := true; units := Dev.Count();
  if units > Max then units := Max end;
  for u := 0 to units - 1 do
    live[u] := Virtio1.Open(u, dev[u]) & (dev[u].cfg # 0);
    if live[u] then live[u] := Virtio1.Start(dev[u]) end;
    if live[u] then live[u] := Virtio1.Queue(dev[u], 0, 16, q[u]) end;
    if live[u] then Virtio1.Ready(dev[u]); req[u] := Dev.Buffer(2 * Sector); Dev.Ack(u) end
  end
end Init;

(*@ purpose: Дисков у процесса (при первом вызове -- запустить их).
    post 60: (result >= 0) & (result <= Max)
    modifies: tried, units, dev, live, q, req, память области, таблицы IOMMU, io
    example: Units() = 2 -- два слова "pci:1af4:1042" у процесса
*)
procedure Units*(): integer;
  var result: integer;
begin
  if ~tried then Init end;
  result := units;
  assert((result >= 0) & (result <= Max), 60);
  return result
end Units;

(*@ purpose: Размер диска u в секторах (настройки устройства, +0, 64 бита); 0 -- диск не
      работает.
    pre 20: (u >= 0) & (u < Units())
    post 60: result >= 0
    modifies: io
    example: Size(0) = 2048 у диска в 1 МиБ
*)
procedure Size*(u: integer): longint;
  var result: longint;
begin
  assert((u >= 0) & (u < Units()), 20);
  result := 0;
  if live[u] then
    result := Machine.Get32(dev[u].cfg + 4) * 100000000H + Machine.Get32(dev[u].cfg)
  end;
  assert(result >= 0, 60);
  return result
end Size;

(*@ purpose: Исполнить запрос вида kind сектора s диска u с данными сектора по адресу data;
      ждать прерываний, пока устройство его не исполнит или не сломается. Результат -- Ok,
      Failed (ошибка устройства) или Broken (диск сломан, например его DMA не пустил IOMMU).
    pre 20: (u >= 0) & (u < Units()) & live[u] & (s >= 0) & (data > 0)
    modifies: q, live, буфер запроса, память по data, io
*)
procedure Request(u, kind: integer; s, data: longint): integer;
  var result, flags, c: integer; r: longint;
begin
  assert((u >= 0) & (u < Units()) & live[u] & (s >= 0) & (data > 0), 20);
  r := req[u];
  Machine.Put64(r, kind); Machine.Put64(r + 8, s); Machine.Put8(r + Status, 0FFH);
  if kind = In then flags := KVirtio.Next + KVirtio.Written else flags := KVirtio.Next end;
  KVirtio.Desc(q[u], 0, r, 16, KVirtio.Next, 1);
  KVirtio.Desc(q[u], 1, data, Sector, flags, 2);
  KVirtio.Desc(q[u], 2, r + Status, 1, KVirtio.Written, 0);
  KVirtio.Submit(q[u], 0); result := Failed;
  (*@ invariant -: запрос ещё не исполнен, диск не сломан
      variant: -
  *)
  while (result = Failed) & ~KVirtio.Done(q[u]) do
    if Virtio1.Broken(dev[u]) then result := Broken
    else Dev.Wait(u); c := Virtio1.Cause(dev[u]); Dev.Ack(u)
    end
  end;
  if result = Broken then live[u] := false
  elsif Machine.Get8(r + Status) = 0 then result := Ok
  end;
  return result
end Request;

(*@ purpose: Прочитать сектор s диска u в buf[0..Sector); ложь -- ошибка или диск не работает.
    pre 20: (u >= 0) & (u < Units()) & (s >= 0)
    pre 21: len(buf) >= Sector
    modifies: buf, q, live, буфер запроса, io
    example: Read(0, 0, buf) -- первый сектор первого диска
*)
procedure Read*(u: integer; s: longint; var buf: array of char): boolean;
  var result: boolean;
begin
  assert((u >= 0) & (u < Units()) & (s >= 0), 20);
  assert(len(buf) >= Sector, 21);
  result := live[u];
  if result then result := (s < Size(u)) & (Request(u, In, s, req[u] + Sector) = Ok) end;
  if result then Machine.Copy(req[u] + Sector, Machine.Adr(buf), Sector) end;
  return result
end Read;

(*@ purpose: Записать buf[0..Sector) в сектор s диска u; ложь -- ошибка или диск не работает.
    pre 20: (u >= 0) & (u < Units()) & (s >= 0)
    pre 21: len(buf) >= Sector
    modifies: q, live, буфер запроса, io, диск
    example: Write(0, 1, buf)
*)
procedure Write*(u: integer; s: longint; var buf: array of char): boolean;
  var result: boolean;
begin
  assert((u >= 0) & (u < Units()) & (s >= 0), 20);
  assert(len(buf) >= Sector, 21);
  result := live[u] & (s < Size(u));
  if result then
    Machine.Copy(Machine.Adr(buf), req[u] + Sector, Sector);
    result := Request(u, Out, s, req[u] + Sector) = Ok
  end;
  return result
end Write;

(*@ purpose: Проверка IOMMU: прочитать сектор 0 диска u в жертву -- буфер обменной кучи вида
      Buffer, не отданный устройству (без Grant), заполненный Fill. Результат -- исход
      запроса (с IOMMU -- Broken: диск сломан и больше не работает); intact -- жертва цела.
    pre 20: (u >= 0) & (u < Units())
    modifies: intact, q, live, буфер запроса, память области, io
    example: Probe(1, intact) = Broken, intact
*)
procedure Probe*(u: integer; var intact: boolean): integer;
  var result, i: integer; v: longint;
begin
  assert((u >= 0) & (u < Units()), 20);
  KIdle.Enter;
  v := KXMem.New(Sector + Page, KXMem.Buffer, KXHeap.Mine());
  KIdle.Leave;
  v := (v + Page - 1) div Page * Page; Machine.Fill(v, Sector, Fill);
  result := Failed;
  if live[u] then result := Request(u, In, 0, v) end;
  intact := true;
  for i := 0 to Sector - 1 do intact := intact & (Machine.Get8(v + i) = Fill) end;
  return result
end Probe;

end MBlk.
