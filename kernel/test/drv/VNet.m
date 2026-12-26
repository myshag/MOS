(*@ module: VNet
    kind: system
    purpose: Сетевая карта virtio (virtio-net по PCI, старый интерфейс) в процессе кольца 3
      (docs/KERNEL.md, разделы 18, 20): то же, что KNet ядра, но порты открыты процессу, очереди
      и буферы кадров -- буферы обменной кучи (Dev.Buffer, адреса физические), а приёма и
      отправки процесс ждёт прерыванием (Dev.Wait), не занимая процессор.
    note: Карту даёт процессу слово пускача "pci:1af4:1000" (устройство 0 процесса); она
      запускается при первом обращении (Present). Возможностей драйвер не принимает, поэтому
      перед кадром -- заголовок virtio-net из Head = 10 байтов (нули при отправке). Очередь
      0 -- приём: в ней всегда один буфер rx (описатель 0), устройство пишет в него кадр,
      длина -- в записи использованных; после приёма буфер выдаётся снова. Очередь 1 --
      отправка: кадр копируется в tx и исполняется по одному. Кадры, пришедшие, пока буфера
      нет, устройство держит у себя. Адрес MAC -- настройки устройства (порты Config ..
      Config + 5). После каждого прерывания причина снимается (KVirtio.Cause) и устройству
      снова можно просить прерывания (Dev.Ack).
*)
module VNet;

import Dev, KVirtio, Machine;

const
  Head = 10;            (* заголовок virtio-net перед кадром *)
  Frame* = 1514;        (* наибольший кадр Ethernet без контрольной суммы *)
  Mac* = 6;             (* байтов адреса MAC *)

var
  found, tried: boolean;   (* карта есть; запуск уже был *)
  io: integer;             (* порты карты *)
  rq, tq: KVirtio.Queue;   (* приём, отправка *)
  rx, tx: longint;         (* буферы приёма и отправки: заголовок и кадр *)

(*@ purpose: Выдать устройству буфер приёма rx.
    modifies: rq, io
    example: Post после приёма кадра
*)
procedure Post;
begin
  KVirtio.Desc(rq, 0, rx, Head + Frame, KVirtio.Written, 0);
  KVirtio.Submit(rq, 0)
end Post;

(*@ purpose: Ждать прерывания карты, снять его причину и снова разрешить его.
    modifies: задачи, io
    example: while ~KVirtio.Done(tq) do Pause end
*)
procedure Pause;
  var c: integer;
begin
  Dev.Wait(0); c := KVirtio.Cause(io); Dev.Ack(0)
end Pause;

(*@ purpose: Запустить карту процесса: очереди 0 и 1 и буферы кадров в обменной куче,
      прерывания разрешены, буфер приёма выдан.
    modifies: found, tried, io, rq, tq, rx, tx, память области, io
*)
procedure Init;
begin
  tried := true; found := Dev.Count() > 0;
  if found then io := Dev.Io(0); found := io > 0 end;
  if found then
    KVirtio.Start(io, 0);
    KVirtio.Place(io, 0, Dev.Buffer(KVirtio.Bytes(io, 0)), rq);
    KVirtio.Place(io, 1, Dev.Buffer(KVirtio.Bytes(io, 1)), tq);
    KVirtio.Ready(io);
    rx := Dev.Buffer(Head + Frame); tx := Dev.Buffer(Head + Frame);
    Post;
    Dev.Ack(0)
  end
end Init;

(*@ purpose: Сетевая карта есть и запущена (при первом вызове -- запустить её).
    modifies: found, tried, io, rq, tq, rx, tx, память области, io
    example: Present() -- истина у процесса со словом "pci:1af4:1000"
*)
procedure Present*(): boolean;
  var result: boolean;
begin
  if ~tried then Init end;
  result := found;
  return result
end Present;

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

(*@ purpose: Отправить кадр Ethernet f[0 .. n) (адреса, тип, данные); ждать прерываний, пока
      карта его не заберёт; истина -- кадр отдан (карта есть).
    pre 20: (n >= 14) & (n <= Frame) & (n <= len(f))
    modifies: tx, tq, io
    example: Send(arp, 42)
*)
procedure Send*(var f: array of char; n: integer): boolean;
  var result: boolean;
begin
  assert((n >= 14) & (n <= Frame) & (n <= len(f)), 20);
  result := Present();
  if result then
    Machine.Fill(tx, Head, 0);
    Machine.Copy(Machine.Adr(f), tx + Head, n);
    KVirtio.Desc(tq, 0, tx, Head + n, 0, 0);
    KVirtio.Submit(tq, 0);
    (*@ invariant -: кадр ещё не отдан
        variant: -
    *)
    while ~KVirtio.Done(tq) do Pause end
  end;
  return result
end Send;

(*@ purpose: Следующий принятый кадр -- в f (не больше len(f) байтов); результат -- длина
      кадра без заголовка virtio. Кадра нет: block -- ждать прерываний, пока он не придёт;
      ~block -- сразу 0. Карты нет -- 0 (имя wait -- стандартное, L-16).
    post 60: (result >= 0) & (result <= len(f))
    modifies: f, rx, rq, io
    example: n := Receive(f, true)
*)
procedure Receive*(var f: array of char; block: boolean): integer;
  var result, n: integer; got: boolean;
begin
  result := 0; got := false;
  if Present() then
    got := KVirtio.Done(rq);
    (*@ invariant -: кадра ещё нет, его ждут
        variant: -
    *)
    while ~got & block do Pause; got := KVirtio.Done(rq) end
  end;
  if got then
    n := KVirtio.Length(rq) - Head;
    if n > len(f) then n := len(f) end;
    if n > 0 then Machine.Copy(rx + Head, Machine.Adr(f), n); result := n end;
    Post
  end;
  assert((result >= 0) & (result <= len(f)), 60);
  return result
end Receive;

end VNet.
