(*@ module: Ip
    kind: lib
    purpose: Сборка и разбор кадров Ethernet, ARP и IPv4 в массивах знаков (знак -- байт,
      числа в кадре -- big-endian); адрес IPv4 -- longint «как пишется»: 10.0.2.15 = 0A00020FH.
    note: Заголовок IPv4 всегда без параметров (IHL 5): данные пакета лежат с f[Eth + Hdr].
      Контрольная сумма -- RFC 1071. Кадр не дополняется до 60 байтов. Число параметров не
      больше 6 (S-2), поэтому Packet не пишет адреса MAC (их пишет Ether), а Payload не
      отдаёт начало данных: оно всегда Eth + Hdr.
*)
module Ip;

const
  Eth* = 14;            (* заголовок Ethernet: адреса MAC получателя и отправителя, тип *)
  Hdr* = 20;            (* заголовок IPv4 без параметров *)
  Arp* = 806H;          (* тип Ethernet: ARP *)
  Ipv4* = 800H;         (* тип Ethernet: IPv4 *)
  Icmp* = 1;            (* протокол IPv4: ICMP *)
  Udp* = 17;            (* протокол IPv4: UDP *)
  ArpLen = 42;          (* кадр ARP: Eth + 28 *)
  Ttl = 64;             (* время жизни пакета *)
  Df = 4000H;           (* флаг «не фрагментировать» *)
  Limit = 100000000H;   (* граница адреса IPv4 и 32-битного числа *)

type
  Mac* = array 6 of char;   (* адрес MAC *)

(*@ purpose: 16-битное число big-endian из f[at .. at + 2).
    pre 20: (at >= 0) & (at + 2 <= len(f))
    post 60: (result >= 0) & (result < 10000H)
    modifies: -
    example: при f[12] = 8X, f[13] = 6X -- Get16(f, 12) = 806H
*)
procedure Get16*(var f: array of char; at: integer): integer;
  var result: integer;
begin
  assert((at >= 0) & (at + 2 <= len(f)), 20);
  result := ord(f[at]) * 256 + ord(f[at + 1]);
  assert((result >= 0) & (result < 10000H), 60);
  return result
end Get16;

(*@ purpose: Записать v 16-битным числом big-endian в f[at .. at + 2).
    pre 20: (at >= 0) & (at + 2 <= len(f))
    pre 21: (v >= 0) & (v < 10000H)
    modifies: f
    example: Put16(f, 12, 800H) -- f[12] = 8X, f[13] = 0X
*)
procedure Put16*(var f: array of char; at, v: integer);
begin
  assert((at >= 0) & (at + 2 <= len(f)), 20);
  assert((v >= 0) & (v < 10000H), 21);
  f[at] := chr(v div 256); f[at + 1] := chr(v mod 256)
end Put16;

(*@ purpose: 32-битное число big-endian без знака из f[at .. at + 4).
    pre 20: (at >= 0) & (at + 4 <= len(f))
    post 60: (result >= 0) & (result < Limit)
    modifies: -
    example: при f[26 .. 30) = 10, 0, 2, 2 -- Get32(f, 26) = 0A000202H
*)
procedure Get32*(var f: array of char; at: integer): longint;
  var result: longint;
begin
  assert((at >= 0) & (at + 4 <= len(f)), 20);
  result := long(Get16(f, at)) * 10000H + long(Get16(f, at + 2));
  assert((result >= 0) & (result < Limit), 60);
  return result
end Get32;

(*@ purpose: Записать v 32-битным числом big-endian в f[at .. at + 4).
    pre 20: (at >= 0) & (at + 4 <= len(f))
    pre 21: (v >= 0) & (v < Limit)
    modifies: f
    example: Put32(f, 26, 0A00020FH) -- f[26 .. 30) = 10, 0, 2, 15
*)
procedure Put32*(var f: array of char; at: integer; v: longint);
begin
  assert((at >= 0) & (at + 4 <= len(f)), 20);
  assert((v >= 0) & (v < Limit), 21);
  Put16(f, at, short(v div 10000H)); Put16(f, at + 2, short(v mod 10000H))
end Put32;

(*@ purpose: Контрольная сумма Интернета (RFC 1071): дополнение до единицы суммы init и
      16-битных слов big-endian из f[at .. at + n) (нечётный последний байт -- старший байт
      слова). Для проверки суммируют вместе с полем суммы: верно -- результат 0.
    pre 20: (at >= 0) & (n >= 0) & (at + n <= len(f))
    pre 21: (init >= 0) & (init < Limit)
    post 60: (result >= 0) & (result < 10000H)
    modifies: -
    example: заголовок IPv4 4500 0073 0000 4000 4011 0000 c0a8 0001 c0a8 00c7 с f[14]:
      Sum(f, 14, 20, 0) = 0B861H (слова: 2479CH, свёртка 479EH, дополнение 0B861H);
      с полем суммы 0B861H -- Sum(f, 14, 20, 0) = 0
*)
procedure Sum*(var f: array of char; at, n: integer; init: longint): integer;
  var result, i: integer; s: longint;
begin
  assert((at >= 0) & (n >= 0) & (at + n <= len(f)), 20);
  assert((init >= 0) & (init < Limit), 21);
  s := init;
  for i := 0 to n div 2 - 1 do
    s := s + long(ord(f[at + 2 * i])) * 256 + long(ord(f[at + 2 * i + 1]))
  end;
  if n mod 2 = 1 then s := s + long(ord(f[at + n - 1])) * 256 end;
  (*@ invariant -: s по модулю FFFFH равно сумме слов и init по модулю FFFFH
      variant: s
  *)
  while s >= 10000H do s := s div 10000H + s mod 10000H end;
  result := 0FFFFH - short(s);
  assert((result >= 0) & (result < 10000H), 60);
  return result
end Sum;

(*@ purpose: Заголовок Ethernet в f[0 .. Eth): получатель dst, отправитель src, тип kind.
    pre 20: len(f) >= Eth
    pre 21: (kind >= 0) & (kind < 10000H)
    modifies: f
    example: Ether(f, gw, me, Ipv4) -- f[0 .. 6) = gw, f[6 .. 12) = me, f[12] = 8X, f[13] = 0X
*)
procedure Ether*(var f: array of char; dst, src: Mac; kind: integer);
  var i: integer;
begin
  assert(len(f) >= Eth, 20);
  assert((kind >= 0) & (kind < 10000H), 21);
  for i := 0 to 5 do f[i] := dst[i]; f[6 + i] := src[i] end;
  Put16(f, 12, kind)
end Ether;

(*@ purpose: Кадр запроса ARP «у кого адрес ip? скажите myip» от me на FF:FF:FF:FF:FF:FF в
      f[0 .. 42); результат -- длина кадра.
    pre 20: len(f) >= 42
    pre 21: (myip >= 0) & (myip < Limit) & (ip >= 0) & (ip < Limit)
    post 60: result = 42
    modifies: f
    example: Ask(f, me, 0A00020FH, 0A000202H) = 42 -- кто 10.0.2.2? скажите 10.0.2.15
*)
procedure Ask*(var f: array of char; me: Mac; myip, ip: longint): integer;
  var result, i: integer;
begin
  assert(len(f) >= 42, 20);
  assert((myip >= 0) & (myip < Limit) & (ip >= 0) & (ip < Limit), 21);
  for i := 0 to 5 do
    f[i] := 0FFX; f[6 + i] := me[i]; f[22 + i] := me[i]; f[32 + i] := 0X
  end;
  Put16(f, 12, Arp);
  Put16(f, 14, 1);                      (* оборудование: Ethernet *)
  Put16(f, 16, Ipv4);                   (* протокол: IPv4 *)
  f[18] := 6X; f[19] := 4X;             (* длины адресов MAC и IPv4 *)
  Put16(f, 20, 1);                      (* запрос *)
  Put32(f, 28, myip); Put32(f, 38, ip);
  result := ArpLen;
  assert(result = 42, 60);
  return result
end Ask;

(*@ purpose: f[0 .. n) -- ответ ARP (тип 0806H, Ethernet, IPv4, длины 6 и 4, код 2) от
      адреса ip: истина и MAC отправителя в mac; иначе ложь и mac -- нули.
    pre 20: (n >= 0) & (n <= len(f))
    pre 21: (ip >= 0) & (ip < Limit)
    modifies: mac
    example: ответ шлюза QEMU -- Answer(f, n, 0A000202H, mac) истина, mac = 52:55:0a:00:02:02
*)
procedure Answer*(var f: array of char; n: integer; ip: longint; var mac: Mac): boolean;
  var result: boolean; i: integer;
begin
  assert((n >= 0) & (n <= len(f)), 20);
  assert((ip >= 0) & (ip < Limit), 21);
  result := (n >= ArpLen) & (Get16(f, 12) = Arp) & (Get16(f, 14) = 1)
    & (Get16(f, 16) = Ipv4) & (f[18] = 6X) & (f[19] = 4X) & (Get16(f, 20) = 2);
  result := result & (Get32(f, 28) = ip);
  for i := 0 to 5 do
    if result then mac[i] := f[22 + i] else mac[i] := 0X end
  end;
  return result
end Answer;

(*@ purpose: Тип Ethernet IPv4 в f[12 .. 14) и заголовок IPv4 в f[Eth .. Eth + Hdr) (версия 4,
      IHL 5, длина Hdr + n, номер 0, флаг DF, TTL 64, протокол proto, сумма) для данных n
      байтов, уже лежащих с f[Eth + Hdr]; результат -- длина кадра Eth + Hdr + n.
    pre 20: (n >= 0) & (Eth + Hdr + n <= len(f)) & (Hdr + n < 10000H)
    pre 21: (proto >= 0) & (proto < 256)
    pre 22: (srcip >= 0) & (srcip < Limit) & (dstip >= 0) & (dstip < Limit)
    post 60: result = Eth + Hdr + n
    post -: адреса MAC f[0 .. 12) не меняются -- их пишет вызывающий (Ether)
    modifies: f
    example: для данных 95 байтов UDP от 192.168.0.1 к 192.168.0.199 --
      Packet(f, 0C0A80001H, 0C0A800C7H, Udp, 95) = 129, заголовок
      4500 0073 0000 4000 4011 b861 c0a8 0001 c0a8 00c7
*)
procedure Packet*(var f: array of char; srcip, dstip: longint; proto, n: integer): integer;
  var result: integer;
begin
  assert((n >= 0) & (Eth + Hdr + n <= len(f)) & (Hdr + n < 10000H), 20);
  assert((proto >= 0) & (proto < 256), 21);
  assert((srcip >= 0) & (srcip < Limit) & (dstip >= 0) & (dstip < Limit), 22);
  Put16(f, 12, Ipv4);
  f[Eth] := 45X; f[Eth + 1] := 0X;      (* версия 4, IHL 5; тип обслуживания *)
  Put16(f, Eth + 2, Hdr + n);
  Put16(f, Eth + 4, 0);                 (* номер пакета *)
  Put16(f, Eth + 6, Df);                (* флаги и смещение фрагмента *)
  f[Eth + 8] := chr(Ttl); f[Eth + 9] := chr(proto);
  Put16(f, Eth + 10, 0);
  Put32(f, Eth + 12, srcip); Put32(f, Eth + 16, dstip);
  Put16(f, Eth + 10, Sum(f, Eth, Hdr, 0));
  result := Eth + Hdr + n;
  assert(result = Eth + Hdr + n, 60);
  return result
end Packet;

(*@ purpose: f[0 .. n) -- пакет IPv4 (тип 0800H, версия 4, IHL 5, не фрагмент) протокола
      proto с верной суммой заголовка и длиной не больше n - Eth: истина, адреса srcip и
      dstip, данные с f[Eth + Hdr] длины bytes; иначе ложь и нули.
    pre 20: (n >= 0) & (n <= len(f))
    pre 21: (proto >= 0) & (proto < 256)
    post 60: ~result or ((bytes >= 0) & (Eth + Hdr + bytes <= n))
    modifies: srcip, dstip, bytes
    example: для кадра из примера Packet (n = 129) --
      Payload(f, 129, Udp, s, d, b) истина, s = 0C0A80001H, d = 0C0A800C7H, b = 95
*)
procedure Payload*(var f: array of char; n, proto: integer; var srcip, dstip: longint;
    var bytes: integer): boolean;
  var result: boolean; total: integer;
begin
  assert((n >= 0) & (n <= len(f)), 20);
  assert((proto >= 0) & (proto < 256), 21);
  srcip := 0; dstip := 0; bytes := 0; total := 0;
  result := (n >= Eth + Hdr) & (Get16(f, 12) = Ipv4);
  result := result & (f[Eth] = 45X) & (ord(f[Eth + 9]) = proto);
  result := result & (Get16(f, Eth + 6) mod 4000H = 0) & (Sum(f, Eth, Hdr, 0) = 0);
  if result then total := Get16(f, Eth + 2) end;
  result := result & (total >= Hdr) & (total <= n - Eth);
  if result then
    srcip := Get32(f, Eth + 12); dstip := Get32(f, Eth + 16); bytes := total - Hdr
  end;
  assert(~result or ((bytes >= 0) & (Eth + Hdr + bytes <= n)), 60);
  return result
end Payload;

end Ip.
