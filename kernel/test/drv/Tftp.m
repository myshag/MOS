(*@ module: Tftp
    kind: system
    purpose: Клиент TFTP (RFC 1350, режим octet) поверх сервиса Net и разбора Ip, Udp: гость
      10.0.2.15 с порта 1069 читает файл с сервера TFTP QEMU 10.0.2.2:69 (docs/KERNEL.md,
      раздел 19). Сначала ARP шлюза, затем RRQ; первый DATA задаёт порт сервера (TID), ACK
      идут на него; блок короче 512 байтов -- последний.
    note: Ожидание -- опрос Net.Receive без ожидания и Timer.Now: ответ ждём Wait мс и
      повторяем последний кадр до Tries раз. Чужие кадры (ARP, IPv6, другие порты) пропускаем.
*)
module Tftp;

import Ip, Net, Timer, Udp;

const
  Block* = 512;
  ok* = 0; errNet* = 1; errNotFound* = 2; errTimeout* = 3; errRoom* = 4;
  Me = 0A00020FH; Server = 0A000202H;   (* 10.0.2.15 и 10.0.2.2 *)
  Port = 1069; Listen = 69;             (* свой порт и порт сервера для RRQ *)
  Rrq = 1; DataOp = 3; AckOp = 4; ErrorOp = 5; NotFound = 1;
  Wait = 1000; Tries = 5;               (* мс ответа и попыток *)
  ArpWait = 500; ArpTotal = 5000;       (* мс между запросами ARP и всего *)

var
  tx, rx: Net.Data;        (* кадр отправки и кадр приёма *)
  sent: integer;           (* длина кадра tx *)
  mine, gate: Ip.Mac;      (* MAC гостя и шлюза *)
  known: boolean;          (* MAC шлюза узнан *)
  tid: integer;            (* порт сервера; 0 -- ещё нет *)

(*@ purpose: Отправить кадр tx длины sent; результат -- код.
    modifies: io
    example: Push() = ok
*)
procedure Push(): integer;
  var err, result: integer;
begin
  Net.Send(tx, sent, err); result := ok;
  if err # Net.ok then result := errNet end;
  return result
end Push;

(*@ purpose: Узнать MAC гостя и MAC шлюза 10.0.2.2 запросом ARP: повтор раз в ArpWait мс,
      всего ArpTotal мс; результат -- код (нет ответа -- errNet).
    modifies: mine, gate, tx, rx, sent, io
    example: Gateway() = ok -- gate = 52:55:0a:00:02:02
*)
procedure Gateway(): integer;
  var mac: Net.Addr; err, k, m, t0, last, result: integer; done: boolean;
begin
  Net.Address(mac, err); result := errNet;
  if err = Net.ok then
    for k := 0 to Net.Mac - 1 do mine[k] := mac[k] end;
    sent := Ip.Ask(tx, mine, Me, Server); result := Push();
    t0 := Timer.Now(); last := t0; done := false;
    (*@ invariant -: done -- в gate MAC шлюза; запрос ARP послан не позже ArpWait мс назад
        variant: -
    *)
    while (result = ok) & ~done & (Timer.Now() - t0 < ArpTotal) do
      m := Net.Receive(rx, false, err);
      done := (m > 0) & Ip.Answer(rx, m, Server, gate);
      if ~done & (Timer.Now() - last >= ArpWait) then result := Push(); last := Timer.Now() end
    end;
    if (result = ok) & ~done then result := errNet end
  end;
  return result
end Gateway;

(*@ purpose: Записать в tx с at знаки s до 0X и завершающий 0X (не дальше конца данных
      кадра); результат -- позиция за 0X.
    pre 20: (at >= Udp.Start) & (at < Net.Frame)
    post 60: result <= Net.Frame
    modifies: tx
    example: Text("octet", 50) = 56
*)
procedure Text(s: array of char; at: integer): integer;
  var j, result: integer;
begin
  assert((at >= Udp.Start) & (at < Net.Frame), 20);
  j := 0; result := at;
  (*@ invariant -: s[0..j) записаны в tx[at..result)
      variant: len(s) - j
  *)
  while (j < len(s)) & (result < Net.Frame - 1) & (s[j] # 0X) do
    tx[result] := s[j]; inc(result); inc(j)
  end;
  tx[result] := 0X; inc(result);
  assert(result <= Net.Frame, 60);
  return result
end Text;

(*@ purpose: Собрать в tx запрос RRQ файла name (режим octet) с порта Port на порт Listen.
    modifies: tx, sent
    example: Request("story.txt") -- sent = 42 + 2 + 10 + 6
*)
procedure Request(name: array of char);
  var at: integer;
begin
  Ip.Put16(tx, Udp.Start, Rrq);
  at := Text(name, Udp.Start + 2); at := Text("octet", at);
  Ip.Ether(tx, gate, mine, Ip.Ipv4);
  sent := Udp.Build(tx, Me, Server, Port, Listen, at - Udp.Start)
end Request;

(*@ purpose: Собрать в tx подтверждение ACK блока block на порт сервера tid.
    pre 20: (block >= 0) & (tid > 0)
    modifies: tx, sent
    example: Ack(1) -- sent = 46
*)
procedure Ack(block: integer);
begin
  assert((block >= 0) & (tid > 0), 20);
  Ip.Put16(tx, Udp.Start, AckOp); Ip.Put16(tx, Udp.Start + 2, block);
  Ip.Ether(tx, gate, mine, Ip.Ipv4);
  sent := Udp.Build(tx, Me, Server, Port, tid, 4)
end Ack;

(*@ purpose: Ждать до Wait мс датаграмму UDP с 10.0.2.2 на порт Port (с порта tid, если он
      известен) с данными не короче 4 байтов; истина -- она в rx, sport -- порт источника,
      bytes -- длина данных с Udp.Start.
    modifies: rx, sport, bytes, io
    example: Await(sport, bytes) -- истина, sport = 69, bytes = 516
*)
procedure Await(var sport, bytes: integer): boolean;
  var t0, m, err, dport: integer; src: longint; found: boolean;
begin
  t0 := Timer.Now(); found := false;
  (*@ invariant -: found -- в rx нужная датаграмма
      variant: -
  *)
  while ~found & (Timer.Now() - t0 < Wait) do
    m := Net.Receive(rx, false, err);
    if (m > 0) & Udp.Parse(rx, m, src, sport, dport, bytes) then
      found := (src = Server) & (dport = Port) & ((tid = 0) or (sport = tid)) & (bytes >= 4)
    end
  end;
  return found
end Await;

(*@ purpose: Отправить кадр tx и ждать ответа, повторяя отправку до Tries раз; результат --
      код (ответа нет -- errTimeout), ответ -- в rx.
    modifies: rx, sport, bytes, io
    example: Exchange(sport, bytes) = ok
*)
procedure Exchange(var sport, bytes: integer): integer;
  var k, result: integer; got: boolean;
begin
  k := 0; got := false; result := Push();
  (*@ invariant -: послано k + 1 раз, ответа нет, пока ~got
      variant: Tries - k
  *)
  while (result = ok) & ~got & (k < Tries) do
    got := Await(sport, bytes); inc(k);
    if ~got & (k < Tries) then result := Push() end
  end;
  if (result = ok) & ~got then result := errTimeout end;
  return result
end Exchange;

(*@ purpose: Разобрать ответ в rx (порт sport, данных bytes): ERROR -- код; DATA блока expect
      -- данные в buf с n, ACK в tx, expect -- следующий, done у короткого блока (последний
      ACK послан); другой блок или кадр -- ничего (tx повторится).
    pre 20: (bytes >= 4) & (n >= 0)
    modifies: buf, n, expect, done, tid, tx, sent, io
    example: Take(69, 516, buf, n, expect, done) = ok -- n = 512, expect = 2
*)
procedure Take(sport, bytes: integer; var buf: array of char; var n, expect: integer;
    var done: boolean): integer;
  var op, block, d, j, result: integer;
begin
  assert((bytes >= 4) & (n >= 0), 20);
  op := Ip.Get16(rx, Udp.Start); block := Ip.Get16(rx, Udp.Start + 2); result := ok;
  if op = ErrorOp then
    result := errNet;
    if block = NotFound then result := errNotFound end
  elsif (op = DataOp) & (block = expect) then
    tid := sport; d := bytes - 4;
    if n + d > len(buf) then
      result := errRoom
    else
      for j := 0 to d - 1 do buf[n + j] := rx[Udp.Start + 4 + j] end;
      n := n + d; Ack(block); expect := (expect + 1) mod 10000H; done := d < Block;
      if done then result := Push() end
    end
  end;
  return result
end Take;

(*@ purpose: Скачать файл name с 10.0.2.2:69 в buf, n -- байтов; результат -- код: ok,
      errNet (нет сети или ERROR сервера), errNotFound (ERROR 1), errTimeout, errRoom.
    post 60: (n >= 0) & (n <= len(buf))
    modifies: buf, n, io
    example: Fetch("story.txt", buf, n) = ok -- n = 700
*)
procedure Fetch*(name: array of char; var buf: array of char; var n: integer): integer;
  var result, sport, bytes, expect: integer; done: boolean;
begin
  n := 0; tid := 0; result := ok;
  if ~known then result := Gateway(); known := result = ok end;
  if result = ok then
    Request(name); expect := 1; done := false;
    (*@ invariant -: в buf[0..n) блоки 1..expect-1 файла
        variant: -
    *)
    while (result = ok) & ~done do
      result := Exchange(sport, bytes);
      if result = ok then result := Take(sport, bytes, buf, n, expect, done) end
    end
  end;
  assert((n >= 0) & (n <= len(buf)), 60);
  return result
end Fetch;

begin
  known := false; tid := 0; sent := 0
end Tftp.
