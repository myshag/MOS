(*@ module: NetUse
    kind: main
    purpose: Клиент сервиса Net: сетевая карта, которую ведёт драйвер VNet в другом процессе
      кольца 3 (docs/KERNEL.md, разделы 18, 20). Печатает адрес MAC гостя, отправляет запрос ARP
      «кто 10.0.2.2?» от 10.0.2.15 и принимает кадры, пока не придёт ответ ARP шлюза;
      печатает его адрес MAC.
    note: Кадр ARP собирается здесь же (Ip не нужен): заголовок Ethernet 14 байтов, затем
      вид 1, протокол 800h, длины 6 и 4, операция (1 -- запрос, 2 -- ответ), MAC и IP
      отправителя (с 22 и 28), MAC и IP цели (с 32 и 38). Сеть user QEMU: гость 10.0.2.15,
      шлюз 10.0.2.2 с MAC 52:55:0a:00:02:02.
*)
module NetUse;

import Net, Out;

const
  Tries = 64;           (* кадров, принимаемых в ожидании ответа *)
  Ask = 42;             (* длина кадра запроса ARP *)

var
  err, bytes, k: integer;
  mac: Net.Addr;
  buf: Net.Data;
  found: boolean;

(*@ purpose: Напечатать байт c двумя строчными шестнадцатеричными цифрами.
    modifies: io
    example: Hex(chr(52H)) -- "52"
*)
procedure Hex(c: char);
  const Digits = "0123456789abcdef";
  var d: array 17 of char;
begin
  d := Digits;
  Out.Char(d[ord(c) div 16]); Out.Char(d[ord(c) mod 16])
end Hex;

(*@ purpose: Напечатать имя s и адрес MAC из m[at .. at + 6) через двоеточия.
    pre 20: (at >= 0) & (at + Net.Mac <= len(m))
    modifies: io
    example: Show("mac ", mac, 0) -- "mac 52:54:00:12:34:56"
*)
procedure Show(s: array of char; m: array of char; at: integer);
  var i: integer;
begin
  assert((at >= 0) & (at + Net.Mac <= len(m)), 20);
  Out.String(s); Hex(m[at]);
  for i := 1 to Net.Mac - 1 do Out.Char(":"); Hex(m[at + i]) end;
  Out.Ln
end Show;

(*@ purpose: Записать в f[at .. at + 4) байты a, b, c, d.
    pre 20: (at >= 0) & (at + 4 <= len(f))
    modifies: f
    example: Put4(f, 28, 10, 0, 2, 15) -- адрес 10.0.2.15
*)
procedure Put4(var f: array of char; at, a, b, c, d: integer);
begin
  assert((at >= 0) & (at + 4 <= len(f)), 20);
  f[at] := chr(a); f[at + 1] := chr(b); f[at + 2] := chr(c); f[at + 3] := chr(d)
end Put4;

(*@ purpose: Собрать в f запрос ARP «кто 10.0.2.2?» от адреса me и 10.0.2.15 на
      FF:FF:FF:FF:FF:FF.
    pre 20: len(f) >= Ask
    modifies: f
    example: Request(f, mac); Net.Send(f, Ask, err)
*)
procedure Request(var f: array of char; me: Net.Addr);
  var i: integer;
begin
  assert(len(f) >= Ask, 20);
  for i := 0 to Net.Mac - 1 do
    f[i] := 0FFX; f[6 + i] := me[i]; f[22 + i] := me[i]; f[32 + i] := 0X
  end;
  Put4(f, 12, 8, 6, 0, 1);       (* тип ARP; вид Ethernet *)
  Put4(f, 16, 8, 0, 6, 4);       (* протокол IPv4; длины *)
  f[20] := 0X; f[21] := 1X;      (* операция: запрос *)
  Put4(f, 28, 10, 0, 2, 15);     (* IP отправителя *)
  Put4(f, 38, 10, 0, 2, 2)       (* IP цели *)
end Request;

(*@ purpose: f[0 .. n) -- ответ ARP от 10.0.2.2.
    modifies: -
    example: Reply(f, 60) -- истина для ответа шлюза QEMU
*)
procedure Reply(var f: array of char; n: integer): boolean;
  var result: boolean;
begin
  result := (n >= Ask) & (len(f) >= Ask) & (f[12] = 8X) & (f[13] = 6X)
    & (f[20] = 0X) & (f[21] = 2X)
    & (f[28] = 0AX) & (f[29] = 0X) & (f[30] = 2X) & (f[31] = 2X);
  return result
end Reply;

begin
  Net.Address(mac, err); Show("mac ", mac, 0);
  Request(buf, mac); Net.Send(buf, Ask, err);
  k := 0; found := false;
  (*@ invariant -: среди k принятых кадров ответа шлюза не было
      variant: Tries - k
  *)
  while ~found & (k < Tries) do
    bytes := Net.Receive(buf, true, err); found := Reply(buf, bytes); inc(k)
  end;
  if found then Show("gateway ", buf, 22) else Out.String("no gateway"); Out.Ln end
end NetUse.
