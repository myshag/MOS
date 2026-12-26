(*@ module: Tcp
    kind: system
    purpose: Клиент TCP (RFC 9293) поверх сервиса Net и разбора Ip: одно соединение за раз,
      активное открытие с 10.0.2.15 (свой порт 49152, 49153, ... по одному на Open), запись с
      ожиданием подтверждения, чтение по порядку, закрытие с FIN в обе стороны.
    note: Отправка -- «остановись и жди»: сегмент данных (не больше Mss) повторяется раз в
      Wait мс до Tries раз, пока его не подтвердят. Принятое по порядку копится в inq (окно
      Room - have) и подтверждается сразу; чужие кадры пропускаются, на запрос ARP о 10.0.2.15
      отвечаем. Ожидание -- опрос Net.Receive без ожидания и Timer.Now, как в Tftp. Номера
      последовательности -- longint по модулю 2^32. Все кадры собираются в tx: заголовок TCP
      пишется заново при каждой отправке, данные с tx[Data] при этом не трогаются.
*)
module Tcp;

import Ip, Net, Timer;

const
  ok* = 0; errNet* = 1; errTimeout* = 2; errReset* = 3; errClosed* = 4;
  Me = 0A00020FH;                       (* 10.0.2.15 *)
  Proto = 6;                            (* протокол IPv4: TCP *)
  At = 34;                              (* Ip.Eth + Ip.Hdr: заголовок TCP в кадре *)
  Head = 20; Opt = 4;                   (* заголовок TCP и параметр MSS *)
  Data = 54;                            (* At + Head: данные сегмента в кадре *)
  Mss = 1460; Room = 4096;              (* наибольший сегмент и буфер приёма (окно) *)
  Iss = 1000H;                          (* начальный номер последовательности *)
  FirstPort = 49152;                    (* первый свой порт *)
  Fin = 1; Syn = 2; Rst = 4; Psh = 8; Ack = 16;     (* флаги TCP *)
  Closed = 0; SynSent = 1; Est = 2;     (* состояния соединения *)
  Synced = 0; Acked = 1; Arrived = 2; Finished = 3; (* цели ожидания *)
  Wait = 1000; Tries = 5;               (* мс подтверждения и попыток *)
  ArpWait = 500; ArpTotal = 5000;       (* мс между запросами ARP и всего *)
  Linger = 2000;                        (* мс ожидания FIN собеседника при закрытии *)
  Modulo = 100000000H;                  (* 2^32 *)

var
  tx, rx: Net.Data;            (* кадр отправки и кадр приёма *)
  mine, peer: Ip.Mac;          (* MAC гостя и собеседника *)
  remote: longint;             (* адрес IPv4 собеседника *)
  lport, rport, spare: integer;        (* свой порт, порт собеседника, следующий свой *)
  una, nxt, rcvnxt: longint;   (* SND.UNA, SND.NXT, RCV.NXT *)
  state: integer;              (* Closed, SynSent, Est *)
  fin, reset: boolean;         (* принят FIN собеседника; принят RST *)
  inq: array Room of char;     (* принятые и ещё не прочитанные байты *)
  have: integer;               (* их число *)
  sflags, sat, sbytes: integer;        (* разобранный сегмент: флаги, начало и длина данных *)
  sseq, sack: longint;         (* разобранный сегмент: номер и подтверждение *)

(*@ purpose: Отправить кадр tx длины m; результат -- код.
    pre 20: (m >= 14) & (m <= Net.Frame)
    modifies: io
    example: Push(42) = ok
*)
procedure Push(m: integer): integer;
  var err, result: integer;
begin
  assert((m >= 14) & (m <= Net.Frame), 20);
  Net.Send(tx, m, err); result := ok;
  if err # Net.ok then result := errNet end;
  return result
end Push;

(*@ purpose: Разность номеров a - b по модулю 2^32.
    pre 20: (a >= 0) & (a < Modulo) & (b >= 0) & (b < Modulo)
    post 60: (result >= 0) & (result < Modulo)
    modifies: -
    example: Diff(1, 0FFFFFFFFH) = 2
*)
procedure Diff(a, b: longint): longint;
  var result: longint;
begin
  assert((a >= 0) & (a < Modulo) & (b >= 0) & (b < Modulo), 20);
  result := (a - b) mod Modulo;
  assert((result >= 0) & (result < Modulo), 60);
  return result
end Diff;

(*@ purpose: Начальная сумма псевдозаголовка TCP: половины адресов Me и remote, протокол 6 и
      длина сегмента total (сумма от порядка адресов не зависит -- годится и для приёма).
    pre 20: (total >= 0) & (total < 10000H)
    post 60: result >= 0
    modifies: -
    example: Pseudo(24) = 0A00H + 20FH + 0A00H + 264H + 6 + 24 при remote = 10.0.2.100
*)
procedure Pseudo(total: integer): longint;
  var result: longint;
begin
  assert((total >= 0) & (total < 10000H), 20);
  result := Me div 10000H + Me mod 10000H + remote div 10000H + remote mod 10000H
    + long(Proto) + long(total);
  assert(result >= 0, 60);
  return result
end Pseudo;

(*@ purpose: Собрать в tx сегмент TCP с флагами flags, номером seq и n байтами данных, уже
      лежащими с tx[Data + opt] (opt = Opt -- с параметром MSS), и отправить его; поле
      подтверждения -- rcvnxt, если есть флаг Ack; окно -- Room - have. Результат -- код.
    pre 20: (opt = 0) or (opt = Opt)
    pre 21: (n >= 0) & (Data + opt + n <= Net.Frame)
    pre 22: (seq >= 0) & (seq < Modulo) & (flags >= 0) & (flags < 64)
    modifies: tx, io
    example: Emit(Syn, Opt, 0, Iss) = ok -- кадр 58 байтов
*)
procedure Emit(flags, opt, n: integer; seq: longint): integer;
  var hl, result: integer; ackno: longint;
begin
  assert((opt = 0) or (opt = Opt), 20);
  assert((n >= 0) & (Data + opt + n <= Net.Frame), 21);
  assert((seq >= 0) & (seq < Modulo) & (flags >= 0) & (flags < 64), 22);
  hl := Head + opt; ackno := 0;
  if flags div Ack mod 2 = 1 then ackno := rcvnxt end;
  Ip.Put16(tx, At, lport); Ip.Put16(tx, At + 2, rport);
  Ip.Put32(tx, At + 4, seq); Ip.Put32(tx, At + 8, ackno);
  tx[At + 12] := chr(hl div 4 * 16); tx[At + 13] := chr(flags);
  Ip.Put16(tx, At + 14, Room - have);
  Ip.Put16(tx, At + 16, 0); Ip.Put16(tx, At + 18, 0);       (* сумма и срочный указатель *)
  if opt = Opt then tx[Data] := 2X; tx[Data + 1] := 4X; Ip.Put16(tx, Data + 2, Mss) end;
  Ip.Put16(tx, At + 16, Ip.Sum(tx, At, hl + n, Pseudo(hl + n)));
  Ip.Ether(tx, peer, mine, Ip.Ipv4);
  result := Push(Ip.Packet(tx, Me, remote, Proto, hl + n));
  return result
end Emit;

(*@ purpose: Узнать MAC гостя и MAC адреса ip запросом ARP: повтор раз в ArpWait мс, всего
      ArpTotal мс; результат -- код (нет ответа -- errNet).
    pre 20: (ip >= 0) & (ip < Modulo)
    modifies: mine, peer, tx, rx, io
    example: Resolve(0A000264H) = ok -- QEMU отвечает за 10.0.2.100
*)
procedure Resolve(ip: longint): integer;
  var mac: Net.Addr; err, k, m, t0, last, result: integer; done: boolean;
begin
  assert((ip >= 0) & (ip < Modulo), 20);
  Net.Address(mac, err); result := errNet;
  if err = Net.ok then
    for k := 0 to Net.Mac - 1 do mine[k] := mac[k] end;
    result := Push(Ip.Ask(tx, mine, Me, ip));
    t0 := Timer.Now(); last := t0; done := false;
    (*@ invariant -: done -- в peer MAC адреса ip; запрос послан не позже ArpWait мс назад
        variant: -
    *)
    while (result = ok) & ~done & (Timer.Now() - t0 < ArpTotal) do
      m := Net.Receive(rx, false, err);
      done := (m > 0) & Ip.Answer(rx, m, ip, peer);
      if ~done & (Timer.Now() - last >= ArpWait) then
        result := Push(Ip.Ask(tx, mine, Me, ip)); last := Timer.Now()
      end
    end;
    if (result = ok) & ~done then result := errNet end
  end;
  return result
end Resolve;

(*@ purpose: Если rx[0 .. m) -- запрос ARP «у кого 10.0.2.15?», ответить на него из tx.
    pre 20: (m >= 0) & (m <= Net.Frame)
    modifies: tx, io
    example: Reply(60) -- ответ ARP 42 байта, если это запрос о 10.0.2.15
*)
procedure Reply(m: integer);
  var i, r: integer;
begin
  assert((m >= 0) & (m <= Net.Frame), 20);
  if (m >= 42) & (Ip.Get16(rx, 12) = Ip.Arp) & (Ip.Get16(rx, 20) = 1)
      & (Ip.Get32(rx, 38) = Me) then
    for i := 0 to 5 do
      tx[i] := rx[22 + i]; tx[6 + i] := mine[i]; tx[22 + i] := mine[i]; tx[32 + i] := rx[22 + i]
    end;
    Ip.Put16(tx, 12, Ip.Arp); Ip.Put16(tx, 14, 1); Ip.Put16(tx, 16, Ip.Ipv4);
    tx[18] := 6X; tx[19] := 4X; Ip.Put16(tx, 20, 2);
    Ip.Put32(tx, 28, Me); Ip.Put32(tx, 38, Ip.Get32(rx, 28));
    r := Push(42)
  end
end Reply;

(*@ purpose: rx[0 .. m) -- сегмент TCP нашего соединения (IPv4 от remote к Me, порты rport и
      lport, верная сумма, верная длина заголовка): истина и поля sflags, sseq, sack, sat,
      sbytes; иначе ложь.
    pre 20: (m >= 0) & (m <= Net.Frame)
    post 60: ~result or ((sat >= Data) & (sbytes >= 0) & (sat + sbytes <= m))
    modifies: sflags, sseq, sack, sat, sbytes
    example: Parse(58) истина для SYN-ACK с параметром MSS -- sat = 58, sbytes = 0
*)
procedure Parse(m: integer): boolean;
  var result: boolean; src, dst: longint; total, hl: integer;
begin
  assert((m >= 0) & (m <= Net.Frame), 20);
  hl := 0;
  result := Ip.Payload(rx, m, Proto, src, dst, total);
  result := result & (src = remote) & (dst = Me) & (total >= Head);
  result := result & (Ip.Get16(rx, At) = rport) & (Ip.Get16(rx, At + 2) = lport);
  if result then
    result := Ip.Sum(rx, At, total, Pseudo(total)) = 0;
    hl := ord(rx[At + 12]) div 16 * 4
  end;
  result := result & (hl >= Head) & (hl <= total);
  if result then
    sflags := ord(rx[At + 13]) mod 64;
    sseq := Ip.Get32(rx, At + 4); sack := Ip.Get32(rx, At + 8);
    sat := At + hl; sbytes := total - hl
  end;
  assert(~result or ((sat >= Data) & (sbytes >= 0) & (sat + sbytes <= m)), 60);
  return result
end Parse;

(*@ purpose: Принять данные и FIN разобранного сегмента: байты с номера rcvnxt (сколько
      влезет в inq) дописать в inq, FIN за ними -- fin; на сегмент с данными, SYN или FIN
      ответить подтверждением (и на повтор или сегмент не по порядку -- тоже).
    pre 20: (sbytes >= 0) & (sat + sbytes <= Net.Frame)
    modifies: inq, have, rcvnxt, fin, tx, io
    example: Accept() -- после сегмента «hello over tcp» have = 14, послан ACK
*)
procedure Accept;
  var off: longint; k, j, r: integer;
begin
  assert((sbytes >= 0) & (sat + sbytes <= Net.Frame), 20);
  off := Diff(rcvnxt, sseq);
  if off <= long(sbytes) then
    k := sbytes - short(off);
    if k > Room - have then k := Room - have end;
    for j := 0 to k - 1 do inq[have + j] := rx[sat + short(off) + j] end;
    have := have + k; rcvnxt := (rcvnxt + long(k)) mod Modulo;
    if (sflags div Fin mod 2 = 1) & (short(off) + k = sbytes) & ~fin then
      fin := true; rcvnxt := (rcvnxt + 1) mod Modulo
    end
  end;
  if (sbytes > 0) or (sflags mod 4 # 0) then r := Emit(Ack, 0, 0, nxt) end
end Accept;

(*@ purpose: Обработать разобранный сегмент: RST -- reset и Closed; в SynSent SYN-ACK на наш
      SYN -- Est и ACK; в Est -- сдвинуть una по подтверждению и принять данные (Accept).
    modifies: state, reset, una, rcvnxt, inq, have, fin, tx, io
    example: Handle() -- после SYN-ACK state = Est
*)
procedure Handle;
  var r: integer; gap: longint;
begin
  if sflags div Rst mod 2 = 1 then
    reset := true; state := Closed
  elsif state = SynSent then
    if (sflags div Syn mod 2 = 1) & (sflags div Ack mod 2 = 1)
        & (sack = (una + 1) mod Modulo) then
      rcvnxt := (sseq + 1) mod Modulo; una := sack; state := Est;
      r := Emit(Ack, 0, 0, nxt)
    end
  elsif state = Est then
    gap := Diff(sack, una);
    if (sflags div Ack mod 2 = 1) & (gap > 0) & (gap <= Diff(nxt, una)) then una := sack end;
    Accept
  end
end Handle;

(*@ purpose: Взять один кадр без ожидания: сегмент нашего соединения -- обработать (Handle),
      иначе -- ответить, если это запрос ARP о нас.
    modifies: rx, tx, state, reset, una, rcvnxt, inq, have, fin, io
    example: Poll() -- нет кадра: ничего
*)
procedure Poll;
  var m, err: integer;
begin
  m := Net.Receive(rx, false, err);
  if m > 0 then
    if Parse(m) then Handle else Reply(m) end
  end
end Poll;

(*@ purpose: Достигнута ли цель ожидания goal: Synced -- соединение открыто, Acked -- всё
      посланное подтверждено, Arrived -- есть данные или FIN, Finished -- принят FIN.
    pre 20: (goal >= Synced) & (goal <= Finished)
    modifies: -
    example: Done(Acked) истина при una = nxt
*)
procedure Done(goal: integer): boolean;
  var result: boolean;
begin
  assert((goal >= Synced) & (goal <= Finished), 20);
  if goal = Synced then result := state = Est
  elsif goal = Acked then result := una = nxt
  elsif goal = Arrived then result := (have > 0) or fin
  else result := fin
  end;
  return result
end Done;

(*@ purpose: Обрабатывать входящие кадры, пока не достигнута цель goal, не принят RST или не
      прошло ms мс; результат -- цель достигнута.
    pre 20: (goal >= Synced) & (goal <= Finished) & (ms >= 0)
    modifies: rx, tx, state, reset, una, rcvnxt, inq, have, fin, io
    example: Await(Acked, 1000) -- истина, когда пришло подтверждение
*)
procedure Await(goal, ms: integer): boolean;
  var t0: integer; result: boolean;
begin
  assert((goal >= Synced) & (goal <= Finished) & (ms >= 0), 20);
  t0 := Timer.Now();
  (*@ invariant -: цель не достигнута, RST нет, с t0 прошло меньше ms мс -- или выход
      variant: -
  *)
  while ~Done(goal) & ~reset & (Timer.Now() - t0 < ms) do Poll end;
  result := Done(goal);
  return result
end Await;

(*@ purpose: Отправить сегмент (Emit с flags, opt, n, seq) и ждать цели goal по Wait мс,
      повторяя сегмент до Tries раз; результат -- код: ok, errNet, errReset, errTimeout.
    pre 20: (goal >= Synced) & (goal <= Finished)
    modifies: tx, rx, state, reset, una, rcvnxt, inq, have, fin, io
    example: Deliver(Syn, Opt, 0, Iss, Synced) = ok
*)
procedure Deliver(flags, opt, n: integer; seq: longint; goal: integer): integer;
  var k, result: integer; got: boolean;
begin
  assert((goal >= Synced) & (goal <= Finished), 20);
  k := 0; got := false; result := Emit(flags, opt, n, seq);
  (*@ invariant -: сегмент послан k + 1 раз, цель не достигнута, пока ~got
      variant: Tries - k
  *)
  while (result = ok) & ~got & ~reset & (k < Tries) do
    got := Await(goal, Wait); inc(k);
    if ~got & ~reset & (k < Tries) then result := Emit(flags, opt, n, seq) end
  end;
  if reset then result := errReset
  elsif (result = ok) & ~got then result := errTimeout
  end;
  return result
end Deliver;

(*@ purpose: Открыть соединение с ip:port (активное открытие): ARP, SYN с MSS 1460, ждать
      SYN-ACK, ответить ACK; прежнее соединение забывается. Результат -- код: ok, errNet
      (нет сети или ответа ARP), errTimeout, errReset.
    pre 20: (ip > 0) & (ip < 100000000H)
    pre 21: (port > 0) & (port < 10000H)
    modifies: state, io
    example: Open(0A000264H, 7) = ok -- эхо-сервер QEMU на 10.0.2.100:7
*)
procedure Open*(ip: longint; port: integer): integer;
  var result: integer;
begin
  assert((ip > 0) & (ip < 100000000H), 20);
  assert((port > 0) & (port < 10000H), 21);
  state := Closed; reset := false; fin := false; have := 0; rcvnxt := 0;
  remote := ip; rport := port; lport := spare; inc(spare);
  if spare >= 10000H then spare := FirstPort end;
  result := Resolve(ip);
  if result = ok then
    una := Iss; nxt := Iss + 1; state := SynSent;
    result := Deliver(Syn, Opt, 0, Iss, Synced)
  end;
  if result # ok then state := Closed end;
  return result
end Open;

(*@ purpose: Отправить data[0 .. n) сегментами не больше 1460 байтов, каждый -- до его
      подтверждения (повтор раз в секунду, до 5 раз). Результат -- код: ok, errClosed (нет
      соединения), errReset, errTimeout, errNet.
    pre 20: (n >= 0) & (n <= len(data))
    modifies: io
    example: Write(msg, 14) = ok
*)
procedure Write*(var data: array of char; n: integer): integer;
  var result, off, k, j: integer; seq: longint;
begin
  assert((n >= 0) & (n <= len(data)), 20);
  result := ok; off := 0;
  if reset then result := errReset elsif state # Est then result := errClosed end;
  (*@ invariant -: data[0 .. off) отправлены и подтверждены, пока result = ok
      variant: n - off
  *)
  while (result = ok) & (off < n) do
    k := n - off;
    if k > Mss then k := Mss end;
    for j := 0 to k - 1 do tx[Data + j] := data[off + j] end;
    seq := nxt; nxt := (nxt + long(k)) mod Modulo;
    result := Deliver(Ack + Psh, 0, k, seq, Acked);
    off := off + k
  end;
  return result
end Write;

(*@ purpose: Принятые по порядку байты (не больше len(buf)) -- в buf, n -- их число; если их
      нет, ждать до ms мс хотя бы одного. Результат -- код: ok (n > 0), errClosed (FIN
      собеседника и данных нет, или нет соединения), errReset, errTimeout; при отказе n = 0.
    pre 20: ms >= 0
    post 60: (n >= 0) & (n <= len(buf))
    modifies: buf, n, io
    example: Read(buf, n, 2000) = ok -- n = 14, buf = "hello over tcp"
*)
procedure Read*(var buf: array of char; var n: integer; ms: integer): integer;
  var result, k, j, r: integer; got: boolean;
begin
  assert(ms >= 0, 20);
  n := 0; result := errClosed;
  if (state = Est) or (have > 0) or reset then
    got := Await(Arrived, ms);
    if have > 0 then
      k := have;
      if k > len(buf) then k := len(buf) end;
      for j := 0 to k - 1 do buf[j] := inq[j] end;
      for j := 0 to have - k - 1 do inq[j] := inq[j + k] end;
      if (Room - have < Mss) & (state = Est) then have := have - k; r := Emit(Ack, 0, 0, nxt)
      else have := have - k
      end;
      n := k; result := ok
    elsif reset then result := errReset
    elsif ~fin then result := errTimeout
    end
  end;
  assert((n >= 0) & (n <= len(buf)), 60);
  return result
end Read;

(*@ purpose: Закрыть соединение: FIN, ждать его подтверждения и FIN собеседника (на него --
      ACK) или конца ожидания. Результат -- ok; соединения не было -- errClosed.
    modifies: state, io
    example: Close() = ok
*)
procedure Close*(): integer;
  var result: integer; seq: longint; got: boolean;
begin
  result := errClosed;
  if state = Est then
    seq := nxt; nxt := (nxt + 1) mod Modulo;
    if Deliver(Fin + Ack, 0, 0, seq, Acked) = ok then got := Await(Finished, Linger) end;
    state := Closed; result := ok
  end;
  return result
end Close;

begin
  state := Closed; fin := false; reset := false; have := 0; spare := FirstPort;
  lport := FirstPort; rport := 0; remote := 0; una := 0; nxt := 0; rcvnxt := 0;
  sflags := 0; sat := Data; sbytes := 0; sseq := 0; sack := 0
end Tcp.
