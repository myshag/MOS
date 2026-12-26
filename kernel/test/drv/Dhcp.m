(*@ module: Dhcp
    kind: system
    purpose: Клиент DHCP (RFC 2131) поверх сервиса Net и разбора Ip, Udp: широковещательный
      DISCOVER с 0.0.0.0:68 на 255.255.255.255:67, ответ OFFER (адрес yiaddr, сервер --
      параметр 54), REQUEST с параметрами 50 и 54, ответ ACK (или NAK); из ACK -- адрес, маска
      (1), шлюз (3), первый DNS (6), срок аренды (51).
    note: Сообщение BOOTP -- полные 548 байтов (236 + 312 параметров), номер xid постоянный,
      флаг «ответ широковещательно». Ожидание -- опрос Net.Receive без ожидания и Timer.Now:
      ответ ждём Patience мс и повторяем кадр до Tries раз. Кадры не UDP 67 -> 68, не BOOTREPLY,
      с чужим xid, адресом MAC или без «волшебного числа» пропускаем. Адрес назначения IP не
      проверяем: ответ приходит на 255.255.255.255 или на выданный адрес.
*)
module Dhcp;

import Ip, Net, Timer, Udp;

const
  ok* = 0; errNet* = 1; errTimeout* = 2; errNak* = 3;
  Xid = 4D4F5301H;                      (* номер обмена: "MOS" 1 *)
  Cookie = 63825363H;                   (* «волшебное число» перед параметрами *)
  Everyone = 0FFFFFFFFH;                (* 255.255.255.255 *)
  Client = 68; Server = 67;             (* порты клиента и сервера *)
  Body = 548;                           (* длина сообщения BOOTP *)
  Opts = 240;                           (* параметры: за полями 236 байтов и числом *)
  Yiaddr = 16; Chaddr = 28; Magic = 236;   (* смещения полей в сообщении *)
  Discover = 1; Offer = 2; Request = 3; Ack = 5; Nak = 6;   (* типы сообщений *)
  OptMask = 1; OptRouter = 3; OptDns = 6; OptWant = 50; OptLease = 51;
  OptType = 53; OptServer = 54; OptList = 55;
  Patience = 1000; Tries = 4;           (* мс ответа и попыток *)

var
  tx, rx: Net.Data;        (* кадр отправки и кадр приёма *)
  sent: integer;           (* длина кадра tx *)
  mine, all: Ip.Mac;       (* MAC гостя и широковещательный FF:FF:FF:FF:FF:FF *)
  got: integer;            (* длина данных UDP ответа в rx *)
  peer: longint;           (* адрес IP отправителя ответа *)
  kind: integer;           (* тип сообщения ответа *)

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

(*@ purpose: Записать в tx с at параметр code длины 4 со значением v; результат -- позиция за
      ним.
    pre 20: (at >= Udp.Start + Opts) & (at + 6 <= Udp.Start + Body)
    pre 21: (v >= 0) & (v <= Everyone)
    post 60: result = at + 6
    modifies: tx
    example: Addr(299, OptWant, 0A00020FH) = 305 -- 50, 4, 10, 0, 2, 15
*)
procedure Addr(at, code: integer; v: longint): integer;
  var result: integer;
begin
  assert((at >= Udp.Start + Opts) & (at + 6 <= Udp.Start + Body), 20);
  assert((v >= 0) & (v <= Everyone), 21);
  tx[at] := chr(code); tx[at + 1] := 4X; Ip.Put32(tx, at + 2, v);
  result := at + 6;
  assert(result = at + 6, 60);
  return result
end Addr;

(*@ purpose: Собрать в tx широковещательное сообщение DHCP типа msg (Discover или Request):
      BOOTREQUEST, Ethernet, xid, флаг 8000H, chaddr -- mine, число Cookie, параметры 53, 55
      (1, 3, 6, 51), для Request -- 50 (ip) и 54 (host), конец FFH; кадр от 0.0.0.0:68 на
      255.255.255.255:67, MAC получателя FF:FF:FF:FF:FF:FF.
    pre 20: (msg = Discover) or (msg = Request)
    pre 21: (ip >= 0) & (ip <= Everyone) & (host >= 0) & (host <= Everyone)
    post 60: sent = Udp.Start + Body
    modifies: tx, sent
    example: Message(Discover, 0, 0) -- sent = 590
*)
procedure Message(msg: integer; ip, host: longint);
  var j, at: integer;
begin
  assert((msg = Discover) or (msg = Request), 20);
  assert((ip >= 0) & (ip <= Everyone) & (host >= 0) & (host <= Everyone), 21);
  for j := Udp.Start to Udp.Start + Body - 1 do tx[j] := 0X end;
  tx[Udp.Start] := 1X; tx[Udp.Start + 1] := 1X; tx[Udp.Start + 2] := 6X;
  Ip.Put32(tx, Udp.Start + 4, Xid); Ip.Put16(tx, Udp.Start + 10, 8000H);
  for j := 0 to 5 do tx[Udp.Start + Chaddr + j] := mine[j] end;
  Ip.Put32(tx, Udp.Start + Magic, Cookie);
  at := Udp.Start + Opts;
  tx[at] := chr(OptType); tx[at + 1] := 1X; tx[at + 2] := chr(msg);
  tx[at + 3] := chr(OptList); tx[at + 4] := 4X; tx[at + 5] := chr(OptMask);
  tx[at + 6] := chr(OptRouter); tx[at + 7] := chr(OptDns); tx[at + 8] := chr(OptLease);
  at := at + 9;
  if msg = Request then at := Addr(at, OptWant, ip); at := Addr(at, OptServer, host) end;
  tx[at] := 0FFX;
  Ip.Ether(tx, all, mine, Ip.Ipv4);
  sent := Udp.Build(tx, 0, Everyone, Client, Server, Body);
  assert(sent = Udp.Start + Body, 60)
end Message;

(*@ purpose: Число big-endian из первых min(l, 4) байтов rx с at.
    pre 20: (at >= 0) & (l >= 0) & (at + l <= Net.Frame)
    post 60: (result >= 0) & (result <= Everyone)
    modifies: -
    example: при rx[at .. at + 4) = 0, 1, 51H, 80H -- Number(at, 4) = 86400
*)
procedure Number(at, l: integer): longint;
  var j, k: integer; result: longint;
begin
  assert((at >= 0) & (l >= 0) & (at + l <= Net.Frame), 20);
  k := l;
  if k > 4 then k := 4 end;
  result := 0;
  for j := 0 to k - 1 do result := result * 256 + long(ord(rx[at + j])) end;
  assert((result >= 0) & (result <= Everyone), 60);
  return result
end Number;

(*@ purpose: Значение параметра code ответа в rx (данные UDP длины got): первые до 4 байтов
      big-endian; параметра нет или параметры испорчены -- 0.
    pre 20: (got >= Opts) & (Udp.Start + got <= Net.Frame)
    pre 21: (code > 0) & (code < 255)
    post 60: (result >= 0) & (result <= Everyone)
    modifies: -
    example: в ACK QEMU -- Option(OptLease) = 86400, Option(OptDns) = 0A000203H
*)
procedure Option(code: integer): longint;
  var at, stop, c, l: integer; result: longint; done: boolean;
begin
  assert((got >= Opts) & (Udp.Start + got <= Net.Frame), 20);
  assert((code > 0) & (code < 255), 21);
  at := Udp.Start + Opts; stop := Udp.Start + got; result := 0; done := false;
  (*@ invariant -: параметры rx[Udp.Start + Opts .. at) разобраны, code среди них нет
      variant: stop - at
  *)
  while ~done & (at < stop) do
    c := ord(rx[at]); l := 0;
    if at + 1 < stop then l := ord(rx[at + 1]) end;
    if c = 0 then inc(at)
    elsif (c = 0FFH) or (at + 2 + l > stop) then done := true
    elsif c = code then result := Number(at + 2, l); done := true
    else at := at + 2 + l
    end
  end;
  assert((result >= 0) & (result <= Everyone), 60);
  return result
end Option;

(*@ purpose: Тип сообщения DHCP ответа в rx (данные UDP длины bytes): BOOTREPLY, xid, chaddr,
      Cookie совпадают -- значение параметра 53; иначе 0.
    pre 20: (bytes >= 0) & (Udp.Start + bytes <= Net.Frame)
    post 60: (result >= 0) & (result < 256)
    modifies: got
    example: OFFER QEMU -- Kind(548) = Offer
*)
procedure Kind(bytes: integer): integer;
  var j, result: integer; same: boolean;
begin
  assert((bytes >= 0) & (Udp.Start + bytes <= Net.Frame), 20);
  result := 0;
  same := (bytes >= Opts) & (rx[Udp.Start] = 2X) & (Ip.Get32(rx, Udp.Start + 4) = Xid);
  same := same & (Ip.Get32(rx, Udp.Start + Magic) = Cookie);
  for j := 0 to 5 do same := same & (rx[Udp.Start + Chaddr + j] = mine[j]) end;
  if same then got := bytes; result := short(Option(OptType) mod 256) end;
  assert((result >= 0) & (result < 256), 60);
  return result
end Kind;

(*@ purpose: Ждать до Patience мс ответ DHCP с порта 67 на порт 68: для ~final -- OFFER, для
      final -- ACK или NAK; истина -- он в rx, got -- длина данных UDP, peer -- адрес
      отправителя, kind -- тип.
    modifies: rx, got, peer, kind, io
    example: Await(false) -- истина, kind = Offer, peer = 0A000202H
*)
procedure Await(final: boolean): boolean;
  var t0, m, err, sport, dport, bytes: integer; found: boolean;
begin
  t0 := Timer.Now(); found := false;
  (*@ invariant -: found -- в rx нужный ответ
      variant: -
  *)
  while ~found & (Timer.Now() - t0 < Patience) do
    m := Net.Receive(rx, false, err);
    if (m > 0) & Udp.Parse(rx, m, peer, sport, dport, bytes)
        & (sport = Server) & (dport = Client) then
      kind := Kind(bytes);
      found := (~final & (kind = Offer)) or (final & ((kind = Ack) or (kind = Nak)))
    end
  end;
  return found
end Await;

(*@ purpose: Отправить кадр tx и ждать ответа (Await(final)), повторяя отправку до Tries раз;
      результат -- код (ответа нет -- errTimeout), ответ -- в rx.
    modifies: rx, got, peer, kind, io
    example: Exchange(false) = ok -- kind = Offer
*)
procedure Exchange(final: boolean): integer;
  var k, result: integer; found: boolean;
begin
  k := 0; found := false; result := Push();
  (*@ invariant -: послано k + 1 раз, ответа нет, пока ~found
      variant: Tries - k
  *)
  while (result = ok) & ~found & (k < Tries) do
    found := Await(final); inc(k);
    if ~found & (k < Tries) then result := Push() end
  end;
  if (result = ok) & ~found then result := errTimeout end;
  return result
end Exchange;

(*@ purpose: Получить аренду адреса у сервера DHCP: DISCOVER, OFFER, REQUEST, ACK; результат
      -- код: ok (ip, mask, router, dns, secs -- из ACK; нет параметра -- 0), errNet (нет
      сети), errTimeout (нет ответа), errNak (сервер отказал).
    post 60: (result >= ok) & (result <= errNak)
    post -: result # ok -> ip = 0
    modifies: ip, mask, router, dns, secs, io
    example: в сети user QEMU -- Lease(ip, mask, router, dns, secs) = ok, ip = 0A00020FH,
      mask = 0FFFFFF00H, router = 0A000202H, dns = 0A000203H, secs = 86400
*)
procedure Lease*(var ip, mask, router, dns, secs: longint): integer;
  var mac: Net.Addr; err, k, result: integer; host: longint;
begin
  ip := 0; mask := 0; router := 0; dns := 0; secs := 0; result := errNet;
  Net.Address(mac, err);
  if err = Net.ok then
    for k := 0 to Net.Mac - 1 do mine[k] := mac[k]; all[k] := 0FFX end;
    Message(Discover, 0, 0); result := Exchange(false)
  end;
  if result = ok then
    ip := Ip.Get32(rx, Udp.Start + Yiaddr); host := Option(OptServer);
    if host = 0 then host := peer end;
    Message(Request, ip, host); result := Exchange(true)
  end;
  if (result = ok) & (kind = Nak) then result := errNak end;
  if result = ok then
    ip := Ip.Get32(rx, Udp.Start + Yiaddr); mask := Option(OptMask);
    router := Option(OptRouter); dns := Option(OptDns); secs := Option(OptLease)
  else ip := 0
  end;
  assert((result >= ok) & (result <= errNak), 60);
  return result
end Lease;

begin
  sent := 0; got := 0; peer := 0; kind := 0
end Dhcp.
