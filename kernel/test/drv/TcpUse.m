(*@ module: TcpUse
    kind: main
    purpose: Клиент TCP поверх сервиса Net: открыть соединение с эхо-сервером QEMU
      10.0.2.100:7 (guestfwd на команду cat, файл TcpEcho.fwd), дважды послать строку и
      напечатать вернувшееся эхо, закрыть соединение; печатаются коды Open и Close.
*)
module TcpUse;

import Out, Tcp;

const
  Line = 64;           (* наибольшая строка обмена *)
  Patience = 2000;     (* мс ожидания эха на одно чтение *)

var
  err: integer;
  msg, echo, part: array Line of char;

(*@ purpose: Послать строку s (до 0X) и читать эхо, пока не вернутся все её байты; напечатать
      «echo: » и эхо, при отказе -- «echo err » и код.
    pre 20: len(s) <= Line
    modifies: msg, echo, part, err, io
    example: Round("second line") -- печать «echo: second line»
*)
procedure Round(s: array of char);
  var n, got, k, j: integer;
begin
  assert(len(s) <= Line, 20);
  n := 0;
  (*@ invariant -: s[0 .. n) скопированы в msg
      variant: len(s) - n
  *)
  while (n < len(s)) & (s[n] # 0X) do msg[n] := s[n]; inc(n) end;
  err := Tcp.Write(msg, n); got := 0; k := 0;
  (*@ invariant -: echo[0 .. got) -- принятое эхо
      variant: n - got
  *)
  while (err = Tcp.ok) & (got < n) do
    err := Tcp.Read(part, k, Patience);
    if got + k > n then k := n - got end;
    for j := 0 to k - 1 do echo[got + j] := part[j] end;
    got := got + k
  end;
  if err = Tcp.ok then
    Out.String("echo: ");
    for j := 0 to got - 1 do Out.Char(echo[j]) end
  else Out.String("echo err "); Out.Int(err, 0)
  end;
  Out.Ln
end Round;

begin
  err := Tcp.Open(0A000264H, 7);
  Out.String("open err "); Out.Int(err, 0); Out.Ln;
  if err = Tcp.ok then
    Round("hello over tcp"); Round("second line");
    err := Tcp.Close();
    Out.String("closed err "); Out.Int(err, 0); Out.Ln
  end
end TcpUse.
