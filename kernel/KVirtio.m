(*@ module: KVirtio
    kind: system
    purpose: Устройства virtio по PCI (старый интерфейс, legacy, -- регистры в портах BAR0):
      запуск устройства, очереди (descriptor table, available ring, used ring), выдача
      цепочки описателей устройству и ожидание её исполнения.
    note: Регистры в портах io: +0 возможности устройства, +4 принятые возможности, +8 номер
      страницы очереди, +0Ch размер очереди, +0Eh выбор очереди, +10h уведомление, +12h
      состояние, +13h причина прерывания, +14h настройки устройства. Очередь размера n
      лежит в закреплённом блоке KGc с выравниванием на страницу: описатели (16n байтов),
      доступные (6 + 2n), с новой страницы -- использованные (6 + 8n). Память ядра
      отображена сама на себя, поэтому адрес -- физический. Цепочки исполняются по одной.
      Процесс-драйвер (docs/KERNEL.md, раздел 18) кладёт очередь в буфер обменной кучи
      (Bytes, Place: её адреса тоже физические) и ждёт не в Wait (hlt -- команда ядра), а
      прерывания через Dev.Wait. Устройство virtio 1.0 (регистры в памяти, Virtio1) получает
      очередь того же вида (Ring, Attach) и уведомляется записью номера очереди по адресу
      notify, а не в порт.
*)
module KVirtio;

import KGc, Machine;

const
  Page = 4096;
  Next* = 1;            (* флаг описателя: есть следующий *)
  Written* = 2;         (* флаг описателя: устройство пишет в буфер *)
  Config* = 14H;        (* смещение настроек устройства в портах *)
  Ack = 1; Driver = 2; Ok = 4;   (* биты состояния *)

type
  Queue* = record       (* очередь устройства *)
    io: integer;        (* порты устройства *)
    index: integer;     (* номер очереди *)
    size*: integer;     (* описателей *)
    desc, avail, used: longint;   (* адреса частей очереди *)
    next: integer;      (* следующий номер в доступных (по модулю 10000h) *)
    seen: integer;      (* последний просмотренный номер в использованных *)
    notify: longint     (* адрес уведомления virtio 1.0 (0 -- порт io + 10h) *)
  end;

(*@ purpose: n, округлённое вверх до страницы.
    pre 20: n >= 0
    modifies: -
    example: Up(4097) = 8192
*)
procedure Up(n: longint): longint;
  var result: longint;
begin
  assert(n >= 0, 20);
  result := (n + Page - 1) div Page * Page;
  return result
end Up;

(*@ purpose: Сбросить устройство с портами io и признать его: состояние -- Ack + Driver;
      принять возможности features (0 -- никаких).
    pre 20: io > 0
    modifies: io
    example: Start(0C040H, 0)
*)
procedure Start*(io: integer; features: longint);
begin
  assert(io > 0, 20);
  Machine.Out8(io + 12H, 0);
  Machine.Out8(io + 12H, Ack);
  Machine.Out8(io + 12H, Ack + Driver);
  Machine.Out32(io + 4, short(features))
end Start;

(*@ purpose: Устройство с портами io готово к работе: состояние Ok (после Setup очередей).
    pre 20: io > 0
    modifies: io
    example: Ready(0C040H)
*)
procedure Ready*(io: integer);
begin
  assert(io > 0, 20);
  Machine.Out8(io + 12H, Ack + Driver + Ok)
end Ready;

(*@ purpose: Байтов памяти под очередь index устройства с портами io (кратно странице).
    pre 20: (io > 0) & (index >= 0)
    post 60: (result > 0) & (result mod Page = 0)
    modifies: io
    example: Bytes(0C040H, 0) = 10000H у диска QEMU (256 описателей)
*)
procedure Bytes*(io, index: integer): longint;
  var result, n: longint;
begin
  assert((io > 0) & (index >= 0), 20);
  Machine.Out16(io + 0EH, index); n := Machine.In16(io + 0CH);
  result := Up(16 * n + 6 + 2 * n) + Up(6 + 8 * n);
  if n = 0 then result := Page end;
  assert((result > 0) & (result mod Page = 0), 60);
  return result
end Bytes;

(*@ purpose: Настроить очередь index устройства с портами io в памяти a (Bytes(io, index)
      байтов с начала страницы; адрес физический): обнулить её, сообщить номер страницы.
    pre 20: (io > 0) & (index >= 0) & (a > 0) & (a mod Page = 0)
    post 60: q.size > 0
    modifies: q, память по a, io
    example: Place(io, 0, буфер, q)
*)
procedure Place*(io, index: integer; a: longint; var q: Queue);
  var n: longint;
begin
  assert((io > 0) & (index >= 0) & (a > 0) & (a mod Page = 0), 20);
  q.io := io; q.index := index; q.next := 0; q.seen := 0; q.notify := 0;
  Machine.Fill(a, Bytes(io, index), 0);
  q.size := Machine.In16(io + 0CH); n := q.size;
  q.desc := a; q.avail := a + 16 * n; q.used := a + Up(16 * n + 6 + 2 * n);
  Machine.Out32(io + 8, short(a div Page));
  assert(q.size > 0, 60)
end Place;

(*@ purpose: Байтов памяти под очередь из n описателей (кратно странице): описатели и
      доступные, с новой страницы -- использованные.
    pre 20: (n > 0) & (n <= 8000H)
    post 60: (result > 0) & (result mod Page = 0)
    modifies: -
    example: Ring(256) = 10000H
*)
procedure Ring*(n: integer): longint;
  var result: longint;
begin
  assert((n > 0) & (n <= 8000H), 20);
  result := Up(16 * n + 6 + 2 * n) + Up(6 + 8 * n);
  assert((result > 0) & (result mod Page = 0), 60);
  return result
end Ring;

(*@ purpose: Очередь index из n описателей устройства virtio 1.0 в памяти a (Ring(n) байтов с
      начала страницы; адрес физический), уведомление -- запись по адресу notify; память
      обнуляется. Адреса частей (q.desc и прочие) устройству сообщает Virtio1.
    pre 20: (index >= 0) & (n > 0) & (n <= 8000H) & (a > 0) & (a mod Page = 0) & (notify > 0)
    post 60: q.size = n
    modifies: q, память по a
    example: Attach(q, 0, 256, буфер, адрес уведомления)
*)
procedure Attach*(var q: Queue; index, n: integer; a, notify: longint);
begin
  assert((index >= 0) & (n > 0) & (n <= 8000H) & (a > 0) & (a mod Page = 0) & (notify > 0), 20);
  q.io := 0; q.index := index; q.next := 0; q.seen := 0; q.notify := notify; q.size := n;
  Machine.Fill(a, Ring(n), 0);
  q.desc := a; q.avail := a + 16 * n; q.used := a + Up(16 * n + 6 + 2 * n);
  assert(q.size = n, 60)
end Attach;

(*@ purpose: Адрес описателей (part = 0), доступных (1) или использованных (2) очереди q.
    pre 20: (part >= 0) & (part <= 2)
    post 60: result > 0
    modifies: -
    example: Part(q, 0) = q.desc
*)
procedure Part*(var q: Queue; part: integer): longint;
  var result: longint;
begin
  assert((part >= 0) & (part <= 2), 20);
  if part = 0 then result := q.desc elsif part = 1 then result := q.avail else result := q.used end;
  assert(result > 0, 60);
  return result
end Part;

(*@ purpose: Настроить очередь index устройства с портами io в памяти ядра (закреплённый блок
      KGc).
    pre 20: (io > 0) & (index >= 0)
    post 60: q.size > 0
    modifies: q, io
    example: Setup(0C040H, 0, q) -- q.size = 256 у диска QEMU
*)
procedure Setup*(io, index: integer; var q: Queue);
begin
  assert((io > 0) & (index >= 0), 20);
  Place(io, index, Up(KGc.New(Bytes(io, index) + Page)), q);
  assert(q.size > 0, 60)
end Setup;

(*@ purpose: Описатель i очереди q: буфер adr из n байтов, флаги flags (Next, Written),
      следующий next.
    pre 20: (i >= 0) & (i < q.size) & (next >= 0) & (next < q.size)
    pre 21: (n > 0) & (n < 100000000H)
    modifies: q (описатель)
    example: Desc(q, 0, Machine.Adr(head), 16, Next, 1)
*)
procedure Desc*(var q: Queue; i: integer; adr, n: longint; flags, next: integer);
  var d: longint;
begin
  assert((i >= 0) & (i < q.size) & (next >= 0) & (next < q.size), 20);
  assert((n > 0) & (n < 100000000H), 21);
  d := q.desc + 16 * i;
  Machine.Put64(d, adr); Machine.Put32(d + 8, n);
  Machine.Put16(d + 12, flags); Machine.Put16(d + 14, next)
end Desc;

(*@ purpose: Отдать устройству цепочку с первым описателем head и уведомить его.
    pre 20: (head >= 0) & (head < q.size)
    modifies: q, io
    example: Submit(q, 0)
*)
procedure Submit*(var q: Queue; head: integer);
begin
  assert((head >= 0) & (head < q.size), 20);
  Machine.Put16(q.avail + 4 + 2 * (q.next mod q.size), head);
  q.next := (q.next + 1) mod 10000H;
  Machine.Put16(q.avail + 2, q.next);
  if q.notify # 0 then Machine.Put16(q.notify, q.index) else Machine.Out16(q.io + 10H, q.index) end
end Submit;

(*@ purpose: Устройство исполнило ещё одну цепочку (номер в использованных сдвинулся);
      тогда она отмечается просмотренной.
    modifies: q
    example: Done(q) -- ложь, пока диск читает
*)
procedure Done*(var q: Queue): boolean;
  var result: boolean;
begin
  result := Machine.Get16(q.used + 2) # q.seen;
  if result then q.seen := (q.seen + 1) mod 10000H end;
  return result
end Done;

(*@ purpose: Сколько байтов устройство записало в последнюю просмотренную (Done) цепочку
      очереди q -- из записи использованных.
    post 60: result >= 0
    modifies: -
    example: n := Length(rq) после Done(rq) -- длина принятого кадра с заголовком
*)
procedure Length*(var q: Queue): integer;
  var result: integer;
begin
  result := short(Machine.Get32(q.used + 4 + 8 * ((q.seen + 0FFFFH) mod 10000H mod q.size) + 4));
  if result < 0 then result := 0 end;
  assert(result >= 0, 60);
  return result
end Length;

(*@ purpose: Ждать, пока устройство не исполнит цепочку (процессор спит до прерывания:
      устройства или таймера); прерывания должны быть разрешены.
    modifies: q
    example: Submit(q, 0); Wait(q)
*)
procedure Wait*(var q: Queue);
begin
  (*@ invariant -: цепочка ещё не исполнена
      variant: 0
  *)
  while ~Done(q) do Machine.Hlt end
end Wait;

(*@ purpose: Причина прерывания устройства с портами io (чтение её снимает прерывание):
      бит 0 -- очередь, бит 1 -- настройки.
    pre 20: io > 0
    post 60: (result >= 0) & (result < 256)
    modifies: io
    example: Cause(0C040H) = 1
*)
procedure Cause*(io: integer): integer;
  var result: integer;
begin
  assert(io > 0, 20);
  result := Machine.In8(io + 13H);
  assert((result >= 0) & (result < 256), 60);
  return result
end Cause;

end KVirtio.
