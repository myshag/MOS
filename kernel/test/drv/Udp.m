(*@ module: Udp
    kind: lib
    purpose: Сборка и разбор датаграмм UDP (RFC 768) в кадрах Ethernet/IPv4 поверх Ip: заголовок
      UDP с f[Ip.Eth + Ip.Hdr], данные -- с f[Start].
    note: Сумма UDP -- по псевдозаголовку (адреса, 0, протокол 17, длина UDP), заголовку и
      данным; вычисленная сумма 0 передаётся как FFFFH, принятая 0 -- «суммы нет». Число
      параметров не больше 6 (S-2), поэтому Build не пишет адреса MAC: их пишет
      Ip.Ether(f, dst, src, Ip.Ipv4) до или после Build.
*)
module Udp;

import Ip;

const
  Head* = 8;            (* заголовок UDP *)
  Start* = 42;          (* Ip.Eth + Ip.Hdr + Head: данные UDP в кадре *)
  At = 34;              (* Ip.Eth + Ip.Hdr: заголовок UDP в кадре *)
  Limit = 100000000H;   (* граница адреса IPv4 *)

(*@ purpose: Начальная сумма псевдозаголовка UDP: 16-битные половины адресов srcip и dstip,
      протокол 17 и длина UDP bytes.
    pre 20: (srcip >= 0) & (srcip < Limit) & (dstip >= 0) & (dstip < Limit)
    pre 21: (bytes >= 0) & (bytes < 10000H)
    post 60: (result >= 0) & (result < Limit)
    modifies: -
    example: Pseudo(0A00020FH, 0A000202H, 12) = 0A00H + 20FH + 0A00H + 202H + 17 + 12
*)
procedure Pseudo(srcip, dstip: longint; bytes: integer): longint;
  var result: longint;
begin
  assert((srcip >= 0) & (srcip < Limit) & (dstip >= 0) & (dstip < Limit), 20);
  assert((bytes >= 0) & (bytes < 10000H), 21);
  result := srcip div 10000H + srcip mod 10000H + dstip div 10000H + dstip mod 10000H
    + long(Ip.Udp) + long(bytes);
  assert((result >= 0) & (result < Limit), 60);
  return result
end Pseudo;

(*@ purpose: Для данных n байтов, уже лежащих с f[Start], записать заголовок UDP (порты sport и
      dport, длина Head + n, сумма) и заголовок IPv4 (Ip.Packet); результат -- длина кадра.
    pre 20: (n >= 0) & (Start + n <= len(f)) & (Ip.Hdr + Head + n < 10000H)
    pre 21: (sport >= 0) & (sport < 10000H) & (dport >= 0) & (dport < 10000H)
    pre 22: (srcip >= 0) & (srcip < Limit) & (dstip >= 0) & (dstip < Limit)
    post 60: result = Start + n
    post -: адреса MAC f[0 .. 12) не меняются -- их пишет вызывающий (Ip.Ether)
    modifies: f
    example: запрос TFTP из 4 байтов от 10.0.2.15:1069 к 10.0.2.2:69 --
      Build(f, 0A00020FH, 0A000202H, 1069, 69, 4) = 46, длина UDP 12
*)
procedure Build*(var f: array of char; srcip, dstip: longint; sport, dport, n: integer): integer;
  var result, c: integer;
begin
  assert((n >= 0) & (Start + n <= len(f)) & (Ip.Hdr + Head + n < 10000H), 20);
  assert((sport >= 0) & (sport < 10000H) & (dport >= 0) & (dport < 10000H), 21);
  assert((srcip >= 0) & (srcip < Limit) & (dstip >= 0) & (dstip < Limit), 22);
  Ip.Put16(f, At, sport); Ip.Put16(f, At + 2, dport);
  Ip.Put16(f, At + 4, Head + n); Ip.Put16(f, At + 6, 0);
  c := Ip.Sum(f, At, Head + n, Pseudo(srcip, dstip, Head + n));
  if c = 0 then c := 0FFFFH end;
  Ip.Put16(f, At + 6, c);
  result := Ip.Packet(f, srcip, dstip, Ip.Udp, Head + n);
  assert(result = Start + n, 60);
  return result
end Build;

(*@ purpose: f[0 .. n) -- датаграмма UDP в пакете IPv4 (Ip.Payload), длина UDP не больше
      данных пакета, сумма UDP верна или 0: истина, адрес и порт отправителя srcip и sport,
      порт получателя dport, данные с f[Start] длины bytes; иначе ложь и нули.
    pre 20: (n >= 0) & (n <= len(f))
    post 60: ~result or ((bytes >= 0) & (Start + bytes <= n))
    modifies: srcip, sport, dport, bytes
    example: для кадра из примера Build (n = 46) --
      Parse(f, 46, s, sp, dp, b) истина, s = 0A00020FH, sp = 1069, dp = 69, b = 4
*)
procedure Parse*(var f: array of char; n: integer; var srcip: longint;
    var sport, dport, bytes: integer): boolean;
  var result: boolean; dstip: longint; total, u, c: integer;
begin
  assert((n >= 0) & (n <= len(f)), 20);
  sport := 0; dport := 0; bytes := 0; u := 0; c := 0;
  result := Ip.Payload(f, n, Ip.Udp, srcip, dstip, total);
  result := result & (total >= Head);
  if result then u := Ip.Get16(f, At + 4); c := Ip.Get16(f, At + 6) end;
  result := result & (u >= Head) & (u <= total);
  if result & (c # 0) then result := Ip.Sum(f, At, u, Pseudo(srcip, dstip, u)) = 0 end;
  if result then
    sport := Ip.Get16(f, At); dport := Ip.Get16(f, At + 2); bytes := u - Head
  else srcip := 0
  end;
  assert(~result or ((bytes >= 0) & (Start + bytes <= n)), 60);
  return result
end Parse;

end Udp.
