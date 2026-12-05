(*@ module: Net
    kind: main
    purpose: Сетевая карта ядра (KNet): ktest.sh запускает QEMU с картой virtio-net в
      сети user (есть файл Net.net); ARP-запрос шлюзу 10.0.2.2 и его ответ.
*)
module Net;

import KNet, Out;

const Arp = 42;   (* кадр ARP: 14 байтов Ethernet, 28 -- ARP *)

var
  mac: array KNet.Mac of char;
  req, got: array KNet.Frame of char;
  j, n, tries: integer;
  done: boolean;

(*@ purpose: Вывести шестнадцатеричную цифру d.
    pre 20: (d >= 0) & (d < 16)
    modifies: io
    example: Digit(10) -- "a"
*)
procedure Digit(d: integer);
begin
  assert((d >= 0) & (d < 16), 20);
  if d < 10 then Out.Char(chr(ord("0") + d)) else Out.Char(chr(ord("a") + d - 10)) end
end Digit;

(*@ purpose: Вывести байт b двумя шестнадцатеричными цифрами.
    pre 20: (b >= 0) & (b < 256)
    modifies: io
    example: Hex(82) -- "52"
*)
procedure Hex(b: integer);
begin
  assert((b >= 0) & (b < 256), 20);
  Digit(b div 16); Digit(b mod 16)
end Hex;

(*@ purpose: Вывести адрес MAC из s[k .. k + 6) через двоеточие.
    pre 20: (k >= 0) & (k + KNet.Mac <= len(s))
    modifies: io
    example: Mac(mac, 0) -- 52:54:00:12:34:56
*)
procedure Mac(s: array of char; k: integer);
  var i: integer;
begin
  assert((k >= 0) & (k + KNet.Mac <= len(s)), 20);
  for i := 0 to KNet.Mac - 1 do
    if i > 0 then Out.Char(":") end;
    Hex(ord(s[k + i]))
  end
end Mac;

(*@ purpose: Записать в f с позиции k байты b0 .. b3.
    pre 20: (k >= 0) & (k + 4 <= len(f))
    modifies: f
    example: Put4(f, 28, 10, 0, 2, 15) -- адрес 10.0.2.15
*)
procedure Put4(var f: array of char; k, b0, b1, b2, b3: integer);
begin
  assert((k >= 0) & (k + 4 <= len(f)), 20);
  f[k] := chr(b0); f[k + 1] := chr(b1); f[k + 2] := chr(b2); f[k + 3] := chr(b3)
end Put4;

begin
  if ~KNet.Present() then Out.String("no network card"); Out.Ln; halt(1) end;
  KNet.Address(mac);
  Out.String("mac "); Mac(mac, 0); Out.Ln;
  for j := 0 to Arp - 1 do req[j] := 0X end;
  for j := 0 to KNet.Mac - 1 do req[j] := 0FFX; req[6 + j] := mac[j]; req[22 + j] := mac[j] end;
  Put4(req, 12, 8, 6, 0, 1);        (* тип ARP; оборудование Ethernet *)
  Put4(req, 16, 8, 0, 6, 4);        (* протокол IPv4, длины адресов 6 и 4 *)
  req[20] := 0X; req[21] := 1X;       (* запрос *)
  Put4(req, 28, 10, 0, 2, 15);      (* свой адрес *)
  Put4(req, 38, 10, 0, 2, 2);       (* чей адрес ищем: шлюз *)
  KNet.Send(req, Arp);
  done := false; tries := 0;
  (*@ invariant -: ответа ARP ещё нет
      variant: 20 - tries
  *)
  while ~done & (tries < 20) do
    n := KNet.Receive(got, 100); inc(tries);
    done := (n >= Arp) & (got[12] = 8X) & (got[13] = 6X) & (got[21] = 2X)
  end;
  if done then
    Out.String("arp "); Out.Int(ord(got[28]), 0); Out.Char("."); Out.Int(ord(got[29]), 0);
    Out.Char("."); Out.Int(ord(got[30]), 0); Out.Char("."); Out.Int(ord(got[31]), 0);
    Out.String(" is "); Mac(got, 22); Out.Ln
  else Out.String("no arp reply"); Out.Ln
  end;
  if KNet.Interrupts() > 0 then Out.String("interrupts: yes") else Out.String("interrupts: no")
  end;
  Out.Ln
end Net.
