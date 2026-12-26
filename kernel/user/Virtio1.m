(*@ module: Virtio1
    kind: system
    purpose: Устройства virtio 1.0 (современный интерфейс: регистры в памяти BAR) в процессе
      драйвера кольца 3 (docs/KERNEL.md, раздел 19): поиск структур устройства по
      возможностям PCI (Open), запуск с возможностью VERSION_1 (Start), очереди в буферах
      DMA (Queue), готовность (Ready), причина прерывания (Cause) и поломка (Broken).
    note: Возможности PCI производителя (номер 09h) указывают структуры в окнах BAR: вид 1 --
      общие настройки (common), 2 -- уведомления (notify, множитель смещения очереди -- слово
      +16 возможности), 3 -- причина прерывания (isr), 4 -- настройки устройства (cfg). Окна
      BAR ядро отображает в пространство процесса (Dev.Bar). Возможность ACCESS_PLATFORM
      (устройство ходит в память через IOMMU) принимается, если устройство её предлагает,
      -- буферы драйвера и так в его домене (Dev.Buffer). Общие настройки: +0 выбор и +4
      возможности устройства, +8 выбор и +0Ch принятые возможности, +14h состояние (байт),
      +16h выбор очереди, +18h её размер, +1Ch включение, +1Eh смещение уведомления, +20h,
      +28h, +30h -- адреса описателей, доступных и использованных (по два слова). Поля по 64
      бита пишутся двумя словами по 32.
*)
module Virtio1;

import Dev, KVirtio, Machine;

const
  Vendor = 9;                      (* возможность PCI производителя *)
  Common = 1; Notify = 2; Isr = 3; Cfg = 4;   (* виды структур *)
  Ack = 1; Driver = 2; Ok = 4; Features = 8; Reset = 40H;   (* биты состояния *)
  Status = 14H;                    (* состояние в общих настройках *)
  Caps = 48;                       (* возможностей PCI не больше *)
  Spin = 1000000;                  (* попыток дождаться сброса *)

type
  Device* = record                 (* устройство virtio 1.0 процесса *)
    k*: integer;                   (* номер устройства у процесса (Dev) *)
    common, notify, isr: longint;  (* адреса структур в процессе *)
    cfg*: longint;                 (* настройки устройства (0 -- нет) *)
    mult: longint                  (* множитель смещения уведомления *)
  end;

(*@ purpose: Адрес структуры, на которую указывает возможность по смещению at конфигурации
      устройства k: окно BAR + смещение; 0 -- окна нет или структура вне его.
    pre 20: (k >= 0) & (at >= 40H) & (at < 256 - 16) & (at mod 4 = 0)
    post 60: result >= 0
    modifies: io
    example: Place(0, 40H)
*)
procedure Place(k, at: integer): longint;
  var result, bar, off, n, w: longint;
begin
  assert((k >= 0) & (at >= 40H) & (at < 256 - 16) & (at mod 4 = 0), 20);
  result := 0; bar := Dev.Config(k, at + 4) mod 100H;
  off := Dev.Config(k, at + 8); n := Dev.Config(k, at + 12);
  if (bar < 6) & (off >= 0) & (n > 0) then
    w := Dev.Bar(k, short(bar));
    if (w # 0) & (off + n <= Dev.BarSize(k, short(bar))) then result := w + off end
  end;
  assert(result >= 0, 60);
  return result
end Place;

(*@ purpose: Запомнить структуру вида kind по возможности at в d (первую каждого вида).
    pre 20: (k >= 0) & (at >= 40H) & (at < 256 - 16) & (at mod 4 = 0)
    modifies: d, io
    example: Note(d, 0, 40H, Common)
*)
procedure Note(var d: Device; k, at, kind: integer);
begin
  assert((k >= 0) & (at >= 40H) & (at < 256 - 16) & (at mod 4 = 0), 20);
  if (kind = Common) & (d.common = 0) then d.common := Place(k, at)
  elsif (kind = Notify) & (d.notify = 0) then
    d.notify := Place(k, at); d.mult := Dev.Config(k, at + 16)
  elsif (kind = Isr) & (d.isr = 0) then d.isr := Place(k, at)
  elsif (kind = Cfg) & (d.cfg = 0) then d.cfg := Place(k, at)
  end
end Note;

(*@ purpose: Найти структуры устройства k процесса (возможности PCI производителя);
      результат -- есть общие настройки, уведомления и причина прерывания.
    pre 20: k >= 0
    modifies: d, io
    example: Open(0, d) -- диск virtio 1.0 (1af4:1042)
*)
procedure Open*(k: integer; var d: Device): boolean;
  var result: boolean; at, n: integer; w: longint;
begin
  assert(k >= 0, 20);
  d.k := k; d.common := 0; d.notify := 0; d.isr := 0; d.cfg := 0; d.mult := 0; at := 0;
  if Dev.Config(k, 4) div 100000H mod 2 = 1 then at := short(Dev.Config(k, 34H) mod 100H) end;
  n := 0;
  (*@ invariant -: возможности до at просмотрены
      variant: Caps - n
  *)
  while (at >= 40H) & (at < 256 - 16) & (n < Caps) do
    at := at - at mod 4; w := Dev.Config(k, at);
    if w mod 100H = Vendor then Note(d, k, at, short(w div 1000000H mod 100H)) end;
    at := short(w div 100H mod 100H); inc(n)
  end;
  result := (d.common # 0) & (d.notify # 0) & (d.isr # 0) & (d.mult >= 0);
  return result
end Open;

(*@ purpose: Сбросить устройство и запустить его: Ack, Driver, возможности VERSION_1 (и
      ACCESS_PLATFORM, если предложена), FeaturesOk; результат -- устройство их приняло.
    pre 20: d.common # 0
    modifies: io
    example: Start(d)
*)
procedure Start*(var d: Device): boolean;
  var result: boolean; c, f: longint; n: integer;
begin
  assert(d.common # 0, 20);
  c := d.common; Machine.Put8(c + Status, 0); n := 0;
  (*@ invariant -: сброс ещё идёт
      variant: Spin - n
  *)
  while (Machine.Get8(c + Status) # 0) & (n < Spin) do inc(n) end;
  Machine.Put8(c + Status, Ack); Machine.Put8(c + Status, Ack + Driver);
  Machine.Put32(c, 1); f := Machine.Get32(c + 4);
  result := f mod 2 = 1;
  if result then
    Machine.Put32(c + 8, 0); Machine.Put32(c + 0CH, 0);
    Machine.Put32(c + 8, 1); Machine.Put32(c + 0CH, 1 + f div 2 mod 2 * 2);
    Machine.Put8(c + Status, Ack + Driver + Features);
    result := Machine.Get8(c + Status) div Features mod 2 = 1
  end;
  return result
end Start;

(*@ purpose: Записать адрес a в поле по 64 бита по адресу at двумя словами по 32.
    pre 20: (at > 0) & (a >= 0)
    modifies: io
    example: Wide(common + 20H, q.desc)
*)
procedure Wide(at, a: longint);
begin
  assert((at > 0) & (a >= 0), 20);
  Machine.Put32(at, a mod 100000000H); Machine.Put32(at + 4, a div 100000000H)
end Wide;

(*@ purpose: Очередь index устройства d в новом буфере DMA (Dev.Buffer): размер -- как у
      устройства, но не больше most; адреса частей и включение; результат -- очередь есть.
    pre 20: (d.common # 0) & (index >= 0) & (most > 0) & (most <= 8000H)
    modifies: q, память области, таблицы IOMMU, io
    example: Queue(d, 0, 64, q)
*)
procedure Queue*(var d: Device; index, most: integer; var q: KVirtio.Queue): boolean;
  var result: boolean; c, a: longint; n: integer;
begin
  assert((d.common # 0) & (index >= 0) & (most > 0) & (most <= 8000H), 20);
  c := d.common; Machine.Put16(c + 16H, index); n := short(Machine.Get16(c + 18H));
  result := n > 0;
  if result then
    if n > most then n := most; Machine.Put16(c + 18H, n) end;
    a := Dev.Buffer(KVirtio.Ring(n));
    KVirtio.Attach(q, index, n, a, d.notify + Machine.Get16(c + 1EH) * d.mult);
    Wide(c + 20H, KVirtio.Part(q, 0)); Wide(c + 28H, KVirtio.Part(q, 1));
    Wide(c + 30H, KVirtio.Part(q, 2));
    Machine.Put16(c + 1CH, 1)
  end;
  return result
end Queue;

(*@ purpose: Устройство готово к работе: состояние DriverOk (после Queue).
    pre 20: d.common # 0
    modifies: io
    example: Ready(d)
*)
procedure Ready*(var d: Device);
begin
  assert(d.common # 0, 20);
  Machine.Put8(d.common + Status, Ack + Driver + Features + Ok)
end Ready;

(*@ purpose: Причина прерывания (чтение её снимает): бит 0 -- очередь, бит 1 -- настройки.
    pre 20: d.isr # 0
    post 60: (result >= 0) & (result < 256)
    modifies: io
    example: Cause(d) = 1
*)
procedure Cause*(var d: Device): integer;
  var result: integer;
begin
  assert(d.isr # 0, 20);
  result := short(Machine.Get8(d.isr));
  assert((result >= 0) & (result < 256), 60);
  return result
end Cause;

(*@ purpose: Устройство сломалось и ждёт сброса (бит NeedsReset состояния): например, его
      DMA не пустил IOMMU.
    pre 20: d.common # 0
    modifies: io
    example: Broken(d) -- после запроса в чужую память
*)
procedure Broken*(var d: Device): boolean;
  var result: boolean;
begin
  assert(d.common # 0, 20);
  result := Machine.Get8(d.common + Status) div Reset mod 2 = 1;
  return result
end Broken;

end Virtio1.
