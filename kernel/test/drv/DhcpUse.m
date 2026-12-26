(*@ module: DhcpUse
    kind: main
    purpose: Клиент DHCP поверх сервиса Net (docs/KERNEL.md, раздел 21): получить аренду у
      сервера DHCP сети user QEMU (10.0.2.2) и напечатать код, адрес, маску, шлюз, DNS и срок
      аренды; адреса -- через точку.
*)
module DhcpUse;

import Out, Dhcp;

var
  err: integer;
  ip, mask, router, dns, secs: longint;

(*@ purpose: Напечатать слово title, пробел, адрес IPv4 v через точку и перевод строки.
    pre 20: (v >= 0) & (v < 100000000H)
    modifies: io
    example: Dotted("ip", 0A00020FH) -- "ip 10.0.2.15"
*)
procedure Dotted(title: array of char; v: longint);
  var k: integer; d: longint;
begin
  assert((v >= 0) & (v < 100000000H), 20);
  Out.String(title); Out.Char(" ");
  d := 1000000H;
  for k := 0 to 3 do
    Out.Int(short(v div d mod 256), 0);
    if k < 3 then Out.Char(".") end;
    d := d div 256
  end;
  Out.Ln
end Dotted;

begin
  err := Dhcp.Lease(ip, mask, router, dns, secs);
  Out.String("dhcp err "); Out.Int(err, 0); Out.Ln;
  Dotted("ip", ip); Dotted("mask", mask); Dotted("router", router); Dotted("dns", dns);
  Out.String("lease "); Out.LongInt(secs, 0); Out.Ln
end DhcpUse.
