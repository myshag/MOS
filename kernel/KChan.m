(*@ module: KChan
    kind: system
    purpose: Операции каналов (PROCESSES.md, раздел 4; docs/KERNEL.md, разделы 9 и 12):
      okc_send, okc_receive, okc_closed, okc_select, okc_connect, okc_accept -- перенос
      rt/okcproc.c на Оберон-К; каналы и имена -- в общей обменной куче, поэтому те же
      операции связывают задачи разных процессов. Ядро закрепляет имена за процессами (Bind)
      и убирает имена и концы кончившегося процесса (Reap, K-4).
    note: Блок канала и концы -- KXHeap (там же okc_channel, okc_peer, okc_close). Задача,
      которой надо ждать, записывает себя в конец (KXHeap.EWait: код ждущего
      KXHeap.Waiter) и ждёт в KTask.Block; будит её KXHeap.Wake (задачу чужого процесса --
      через ядро). send отдаёт сообщение в путь (владелец KXHeap.Transit), receive -- тому,
      кто принял. Ловушки -- те же, что у рантайма C: null pointer error (3), message is not
      allowed by the contract (12), unexpected message (13). Имя (K-9, K-10) -- блок KXMem
      вида Name: [следующее, отпечаток контракта (0 -- неизвестен), сервер (код владельца
      KXHeap.Mine, 0 -- нет), ждущий accept, число ожидающих разговоров, ждут ли connect
      места, наследник сервера (код владельца, D-5), блок, который сервер передал
      наследнику (KSvc), Cap серверных концов, длина текста, текст]; список имён -- общее
      слово KXMem.
      Пока сервер не принял имя впервые, контракт неизвестен, и connect ждёт; connect
      другого контракта или к неизвестному имени -- 0. accept закрепляет незакреплённое имя
      за своим процессом; accept имени чужого процесса -- 0. Сервер сервиса (KSvc) берёт
      имя (Claim, Owns), разговоры (Take, Watch) и запросы (Ready, Head, Done) так же.
*)
module KChan;

import KIdle, KProc, KTask, KXHeap, KXMem, Machine;

const
  NullPtr = 3; NotAllowed = 12; Unexpected = 13;   (* виды ловушек okc_trap *)
  Cap = KXHeap.Cap;
  NameLen = 120;                                   (* наибольшая длина имени *)
  NFp = 8; NServer = 16; NWait = 24; NCount = 32; NRoom = 40;   (* поля имени *)
  NHeir = 48; NHand = 56;
  NPending = 64; NLen = NPending + 8 * Cap; NText = NLen + 8;
  NameSize = NText + NameLen + 8;

(*@ purpose: Ловушка null pointer error, если конец (или сообщение) v -- 0.
    modifies: io
    example: Check(e, mod, line) в начале send
*)
procedure Check(v, where: longint; at: integer);
begin
  if v = 0 then Machine.Trap(NullPtr, 0, where, at) end
end Check;

(*@ purpose: Текущая задача ждёт на конце e (её будит KXHeap.Wake).
    pre 20: e # 0
    modifies: каналы, задачи, io
    example: while очередь полна do Wait(e, where, at) end
*)
procedure Wait(e, where: longint; at: integer);
begin
  assert(e # 0, 20);
  Machine.Put64(e + KXHeap.EWait, KXHeap.Waiter());
  KTask.Block(where, at);
  Machine.Put64(e + KXHeap.EWait, 0)
end Wait;

(*@ purpose: Открыт ли конец e.
    pre 20: e # 0
    modifies: -
    example: Open(KXHeap.Peer(e))
*)
procedure Open(e: longint): boolean;
  var result: boolean;
begin
  assert(e # 0, 20);
  result := Machine.Get64(e + KXHeap.EOpen) # 0;
  return result
end Open;

(*@ purpose: Число сообщений в очереди стороны d канала ch.
    pre 20: (ch # 0) & ((d = 0) or (d = 1))
    modifies: -
    example: Count(ch, 1) -- сообщения сервера
*)
procedure Count(ch, d: longint): longint;
  var result: longint;
begin
  assert((ch # 0) & ((d = 0) or (d = 1)), 20);
  result := Machine.Get64(ch + KXHeap.CCount + 8 * d);
  return result
end Count;

(*@ purpose: Адрес места k (от начала) в очереди стороны d канала ch: [номер, объект].
    pre 20: (ch # 0) & ((d = 0) or (d = 1)) & (k >= 0)
    modifies: -
    example: Slot(ch, d, 0) -- первое сообщение
*)
procedure Slot(ch, d, k: longint): longint;
  var result: longint;
begin
  assert((ch # 0) & ((d = 0) or (d = 1)) & (k >= 0), 20);
  result := ch + KXHeap.CQueue + d * Cap * 16
    + 16 * ((Machine.Get64(ch + KXHeap.CHead + 8 * d) + k) mod Cap);
  return result
end Slot;

(*@ purpose: Номер сообщения в месте a очереди (i32 со знаком в слове).
    pre 20: a # 0
    modifies: -
    example: Kind(Slot(ch, d, 0)) = номер первого сообщения
*)
procedure Kind(a: longint): longint;
  var result: longint;
begin
  assert(a # 0, 20);
  result := Machine.Get64(a);
  return result
end Kind;

(*@ purpose: okc_send (K-11): послать сообщение номер idx (объект p) в конец e; ждать, пока в
      очереди нет места. Получателя нет -- сообщение освобождается, иначе оно -- в пути.
    symbol: okc_send
    modifies: каналы, задачи, процессы, память кучи, память области, io
    example: send(c, q) -- Send(c, 0, q, @"M.%name", 12)
*)
procedure Send*(e: longint; idx: integer; p, where: longint; at: integer);
  var ch, s, y, d, a: longint;
begin
  KIdle.Enter;
  Check(e, where, at);
  ch := Machine.Get64(e); s := Machine.Get64(e + KXHeap.ESide); y := KXHeap.Peer(e);
  d := Machine.Get32(Machine.Get64(ch + KXHeap.CNext)
    + 4 * (Machine.Get64(ch + KXHeap.CState) * Machine.Get64(ch + KXHeap.CMsgs) + idx));
  Check(p, where, at);
  if d = 0 then Machine.Trap(NotAllowed, 0, where, at) end;
  Machine.Put64(ch + KXHeap.CState, d - 1);
  (*@ invariant -: сообщение ещё не в очереди
      variant: -
  *)
  while (Count(ch, s) = Cap) & Open(y) do Wait(e, where, at) end;
  if ~Open(y) then KXHeap.Dispose(p)
  else
    KXHeap.Own(p, KXHeap.Transit); a := Slot(ch, s, Count(ch, s));
    Machine.Put64(a, idx); Machine.Put64(a + 8, p);
    Machine.Put64(ch + KXHeap.CCount + 8 * s, Count(ch, s) + 1);
    KXHeap.Wake(y)
  end;
  KIdle.Leave
end Send;

(*@ purpose: okc_receive (K-12): принять сообщение номер idx из конца e; 0 -- собеседник
      закрыл канал и очередь пуста. Принятое сообщение принадлежит тому, кто принял.
    symbol: okc_receive
    modifies: каналы, задачи, процессы, память кучи, память области, io
    example: receive(s, r) -- r := Receive(s, 0, @"M.%name", 14)
*)
procedure Receive*(e: longint; idx: integer; where: longint; at: integer): longint;
  var result, ch, d, a, h: longint;
begin
  KIdle.Enter;
  Check(e, where, at);
  ch := Machine.Get64(e); d := 1 - Machine.Get64(e + KXHeap.ESide); result := 0;
  (*@ invariant -: сообщение ещё не принято
      variant: -
  *)
  while (Count(ch, d) = 0) & Open(ch + KXHeap.EndSize * d) do Wait(e, where, at) end;
  if Count(ch, d) > 0 then
    a := Slot(ch, d, 0);
    if Kind(a) # idx then Machine.Trap(Unexpected, 0, where, at) end;
    result := Machine.Get64(a + 8); KXHeap.Own(result, KXHeap.Mine());
    h := ch + KXHeap.CHead + 8 * d;
    Machine.Put64(h, (Machine.Get64(h) + 1) mod Cap);
    Machine.Put64(ch + KXHeap.CCount + 8 * d, Count(ch, d) - 1);
    KXHeap.Wake(ch + KXHeap.EndSize * d)
  end;
  KIdle.Leave;
  return result
end Receive;

(*@ purpose: Собеседник конца e закрыл канал, и его сообщений в очереди нет.
    pre 20: e # 0
    modifies: -
    example: Done(s) -- closed(s)
*)
procedure Done*(e: longint): boolean;
  var result: boolean; ch, d: longint;
begin
  assert(e # 0, 20);
  ch := Machine.Get64(e); d := 1 - Machine.Get64(e + KXHeap.ESide);
  result := ~Open(ch + KXHeap.EndSize * d) & (Count(ch, d) = 0);
  return result
end Done;

(*@ purpose: В конец e пришло сообщение (очередь собеседника не пуста).
    pre 20: e # 0
    modifies: -
    example: if Ready(e) then i := Head(e) end
*)
procedure Ready*(e: longint): boolean;
  var result: boolean; ch: longint;
begin
  assert(e # 0, 20);
  ch := Machine.Get64(e);
  result := Count(ch, 1 - Machine.Get64(e + KXHeap.ESide)) > 0;
  return result
end Ready;

(*@ purpose: Номер первого сообщения, пришедшего в конец e.
    pre 20: (e # 0) & Ready(e)
    modifies: -
    example: r := Receive(e, Head(e), 0, 0)
*)
procedure Head*(e: longint): integer;
  var result: integer; ch: longint;
begin
  assert((e # 0) & Ready(e), 20);
  ch := Machine.Get64(e);
  result := short(Kind(Slot(ch, 1 - Machine.Get64(e + KXHeap.ESide), 0)));
  return result
end Head;

(*@ purpose: okc_closed (K-13): 1 -- собеседник конца e закрыл канал и очередь пуста.
    symbol: okc_closed
    modifies: io
    example: closed(s) -- Closed(s, @"M.%name", 20) # 0
*)
procedure Closed(e, where: longint; at: integer): integer;
  var result: integer;
begin
  KIdle.Enter;
  Check(e, where, at); result := 0;
  if Done(e) then result := 1 end;
  KIdle.Leave;
  return result
end Closed;

(*@ purpose: Номер сообщения альтернативы k select (массив i32 idx; -1 -- closed).
    pre 20: (idx # 0) & (k >= 0)
    modifies: -
    example: Want(idx, 1) = -1 для | closed(s)
*)
procedure Want(idx: longint; k: integer): longint;
  var result: longint;
begin
  assert((idx # 0) & (k >= 0), 20);
  result := Machine.Get32(idx + 4 * k);
  if result >= 80000000H then result := result - 100000000H end;
  return result
end Want;

(*@ purpose: Есть ли среди n альтернатив receive из конца x сообщения номер m.
    pre 20: (n >= 0) & (ends # 0) & (idx # 0)
    modifies: -
    example: Expects(2, ends, idx, s, 1)
*)
procedure Expects(n: integer; ends, idx, x, m: longint): boolean;
  var result: boolean; j: integer;
begin
  assert((n >= 0) & (ends # 0) & (idx # 0), 20);
  result := false;
  for j := 0 to n - 1 do
    if (Machine.Get64(ends + 8 * j) = x) & (Want(idx, j) = m) then result := true end
  end;
  return result
end Expects;

(*@ purpose: Состояние альтернативы k select: 1 -- готова, 0 -- может стать готовой, -1 --
      никогда; сообщение в начале очереди, которого не ждёт ни одна альтернатива, --
      ловушка unexpected message.
    pre 20: (n > 0) & (k >= 0) & (k < n) & (ends # 0) & (idx # 0)
    modifies: io
    example: Alt(2, ends, idx, 0, where, at)
*)
procedure Alt(n, k: integer; ends, idx, where: longint; at: integer): integer;
  var result: integer; x, ch, d, m: longint;
begin
  assert((n > 0) & (k >= 0) & (k < n) & (ends # 0) & (idx # 0), 20);
  x := Machine.Get64(ends + 8 * k); Check(x, where, at);
  ch := Machine.Get64(x); d := 1 - Machine.Get64(x + KXHeap.ESide);
  if Want(idx, k) < 0 then
    result := 0;
    if Done(x) then result := 1 end
  elsif Count(ch, d) > 0 then
    m := Kind(Slot(ch, d, 0)); result := 0;
    if m = Want(idx, k) then result := 1
    elsif ~Expects(n, ends, idx, x, m) then Machine.Trap(Unexpected, 0, where, at)
    end
  elsif Open(ch + KXHeap.EndSize * d) then result := 0
  else result := -1
  end;
  return result
end Alt;

(*@ purpose: Записать в концы альтернатив select ждущего w (0 -- снять).
    pre 20: (n > 0) & (ends # 0)
    modifies: каналы
    example: Mark(n, ends, KXHeap.Waiter()) перед ожиданием
*)
procedure Mark(n: integer; ends, w: longint);
  var k: integer;
begin
  assert((n > 0) & (ends # 0), 20);
  for k := 0 to n - 1 do Machine.Put64(Machine.Get64(ends + 8 * k) + KXHeap.EWait, w) end
end Mark;

(*@ purpose: okc_select (K-14): номер готовой альтернативы или -1, если ни одна уже не станет
      готова. Альтернатива k -- receive сообщения idx[k] из ends[k] (idx[k] >= 0) или
      closed(ends[k]).
    symbol: okc_select
    pre 20: (n > 0) & (ends # 0) & (idx # 0)
    modifies: каналы, задачи, процессы, io
    example: select | receive(a, n): ... | receive(b, n): ... else ... end
*)
procedure Select(n: integer; ends, idx, where: longint; at: integer): integer;
  var result, k, st: integer; alive, stop: boolean;
begin
  assert((n > 0) & (ends # 0) & (idx # 0), 20);
  KIdle.Enter;
  result := -1; stop := false;
  (*@ invariant -: готовой альтернативы ещё не нашлось
      variant: -
  *)
  while ~stop do
    alive := false; k := 0;
    (*@ invariant -: альтернативы до k не готовы
        variant: n - k
    *)
    while (result < 0) & (k < n) do
      st := Alt(n, k, ends, idx, where, at);
      if st = 1 then result := k elsif st = 0 then alive := true end;
      inc(k)
    end;
    if (result >= 0) or ~alive then stop := true
    else Mark(n, ends, KXHeap.Waiter()); KTask.Block(where, at); Mark(n, ends, 0)
    end
  end;
  KIdle.Leave;
  return result
end Select;

(*@ purpose: Совпадает ли текст имени x с k знаками по адресу s.
    pre 20: (x # 0) & (k >= 0)
    modifies: -
    example: Same(x, адрес "times", 5)
*)
procedure Same(x, s, k: longint): boolean;
  var result: boolean; i: longint;
begin
  assert((x # 0) & (k >= 0), 20);
  result := Machine.Get64(x + NLen) = k; i := 0;
  (*@ invariant -: знаки до i совпали
      variant: k - i
  *)
  while result & (i < k) do
    result := Machine.Get8(x + NText + i) = Machine.Get8(s + i); inc(i)
  end;
  return result
end Same;

(*@ purpose: Имя с текстом s (не длиннее n знаков и NameLen; до 0X); make -- создать, если нет.
    modifies: имена, память области
    example: Find(адрес "times", 6, true)
*)
procedure Find(s, n: longint; make: boolean): longint;
  var result, k, names: longint;
begin
  names := KXMem.Slot(KXMem.Names);
  k := 0;
  (*@ invariant -: знаки s до k -- не 0X
      variant: NameLen - k
  *)
  while (k < n) & (k < NameLen) & (Machine.Get8(s + k) # 0) do inc(k) end;
  result := Machine.Get64(names);
  (*@ invariant -: имена до result не совпали
      variant: -
  *)
  while (result # 0) & ~Same(result, s, k) do result := Machine.Get64(result) end;
  if (result = 0) & make then
    result := KXMem.New(NameSize, KXMem.Name, 0); Machine.Copy(s, result + NText, k);
    Machine.Put64(result + NLen, k); Machine.Put64(result, Machine.Get64(names));
    Machine.Put64(names, result)
  end;
  return result
end Find;

(*@ purpose: Разбудить задачи, которые ждут места в очереди имени x или его контракта
      (connect): свои -- все ждущие, чужие -- все процессы.
    pre 20: x # 0
    modifies: имена, задачи, процессы
    example: Room(x) после accept
*)
procedure Room(x: longint);
begin
  assert(x # 0, 20);
  if Machine.Get64(x + NRoom) # 0 then
    Machine.Put64(x + NRoom, 0); KTask.WakeAll; KProc.SignalAll(KProc.Me())
  end
end Room;

(*@ purpose: Имя x обслуживает процесс, который действует, с контрактом c.
    pre 20: (x # 0) & (c # 0)
    modifies: -
    example: while Owns(x, sv) do обслуживать end
*)
procedure Owns*(x, c: longint): boolean;
  var result: boolean;
begin
  assert((x # 0) & (c # 0), 20);
  result := (Machine.Get64(x + NServer) = KXHeap.Mine())
    & (Machine.Get64(x + NFp) = Machine.Get64(c + 16));
  return result
end Owns;

(*@ purpose: Имя s (до 0X, не длиннее n знаков) для сервера с контрактом c: создать, если
      его нет, закрепить за своим процессом, если оно не закреплено, запомнить контракт, если
      он ещё неизвестен (connect, ждущие этого, будятся); результат -- имя, если оно своё и
      контракт тот же, иначе 0.
    pre 20: c # 0
    modifies: имена, задачи, процессы, память области
    example: x := Claim(@okc.contract.T, "times", 6)
*)
procedure Claim*(c, s, n: longint): longint;
  var result: longint;
begin
  assert(c # 0, 20);
  result := Find(s, n, true);
  if Machine.Get64(result + NServer) = 0 then Machine.Put64(result + NServer, KXHeap.Mine()) end;
  if (Machine.Get64(result + NServer) = KXHeap.Mine()) & (Machine.Get64(result + NFp) = 0) then
    Machine.Put64(result + NFp, Machine.Get64(c + 16)); Room(result)
  end;
  if ~Owns(result, c) then result := 0 end;
  return result
end Claim;

(*@ purpose: Отметить, что имя x ждёт задача с кодом w (KXHeap.Waiter; 0 -- никто): её
      разбудит connect.
    pre 20: x # 0
    modifies: имена
    example: Watch(x, KXHeap.Waiter()); KTask.Block(0, 0); Watch(x, 0)
*)
procedure Watch*(x, w: longint);
begin
  assert(x # 0, 20);
  Machine.Put64(x + NWait, w)
end Watch;

(*@ purpose: Следующий ожидающий разговор имени x (серверный конец, теперь свой) или 0, если
      ожидающих нет; connect, ждущие места, будятся.
    pre 20: x # 0
    modifies: имена, каналы, задачи, процессы
    example: e := Take(x)
*)
procedure Take*(x: longint): longint;
  var result: longint;
begin
  assert(x # 0, 20);
  result := 0;
  if Machine.Get64(x + NCount) > 0 then
    result := Machine.Get64(x + NPending); KXHeap.Hold(result, KXHeap.Mine());
    Machine.Copy(x + NPending + 8, x + NPending, 8 * (Machine.Get64(x + NCount) - 1));
    Machine.Put64(x + NCount, Machine.Get64(x + NCount) - 1);
    Room(x)
  end;
  return result
end Take;

(*@ purpose: okc_connect (K-9): соединиться с сервером имени s (n -- длина массива); 0 --
      имя никто не обслуживает, его сервер кончился или контракт другой.
    symbol: okc_connect
    pre 20: c # 0
    modifies: имена, каналы, задачи, процессы, память области, io
    example: connect(c, "times") -- Connect(@okc.contract.T, "times", 6, ...)
*)
procedure Connect*(c, s, n, where: longint; at: integer): longint;
  var result, x, fp: longint;
begin
  assert(c # 0, 20);
  KIdle.Enter;
  x := Find(s, n, false); fp := Machine.Get64(c + 16); result := 0;
  (*@ invariant -: разговор ещё не поставлен в очередь имени
      variant: -
  *)
  while (x # 0) & (Machine.Get64(x + NServer) # 0) & ((Machine.Get64(x + NFp) = 0)
      or (Machine.Get64(x + NFp) = fp) & (Machine.Get64(x + NCount) = Cap)) do
    Machine.Put64(x + NRoom, 1); KTask.Block(where, at); x := Find(s, n, false)
  end;
  if (x # 0) & (Machine.Get64(x + NServer) # 0) & (Machine.Get64(x + NFp) = fp) then
    result := KXHeap.Channel(c); KXHeap.Hold(KXHeap.Peer(result), KXHeap.Transit);
    Machine.Put64(x + NPending + 8 * Machine.Get64(x + NCount), KXHeap.Peer(result));
    Machine.Put64(x + NCount, Machine.Get64(x + NCount) + 1);
    KXHeap.Rouse(Machine.Get64(x + NWait))
  end;
  KIdle.Leave;
  return result
end Connect;

(*@ purpose: okc_accept (K-10): ждать следующего клиента имени s; 0 -- контракт другой или имя
      закреплено за другим процессом.
    symbol: okc_accept
    pre 20: c # 0
    modifies: имена, каналы, задачи, процессы, память области, io
    example: accept(s, "times") -- Accept(@okc.contract.T, "times", 6, ...)
*)
procedure Accept(c, s, n, where: longint; at: integer): longint;
  var result, x: longint;
begin
  assert(c # 0, 20);
  KIdle.Enter;
  x := Claim(c, s, n); result := 0;
  if x # 0 then
    (*@ invariant -: клиент ещё не принят
        variant: -
    *)
    while Machine.Get64(x + NCount) = 0 do
      Watch(x, KXHeap.Waiter()); KTask.Block(where, at); Watch(x, 0)
    end;
    result := Take(x)
  end;
  KIdle.Leave;
  return result
end Accept;

(*@ purpose: Совпадает ли текст имени x со знаками s[f .. k).
    pre 20: (x # 0) & (f >= 0) & (f <= k) & (k <= len(s))
    modifies: -
    example: Like(x, "/svc/echo", 0, 9)
*)
procedure Like(x: longint; s: array of char; f, k: integer): boolean;
  var result: boolean; i: integer;
begin
  assert((x # 0) & (f >= 0) & (f <= k) & (k <= len(s)), 20);
  result := Machine.Get64(x + NLen) = k - f; i := f;
  (*@ invariant -: знаки s[f .. i) совпали
      variant: k - i
  *)
  while result & (i < k) do result := Machine.Get8(x + NText + i - f) = ord(s[i]); inc(i) end;
  return result
end Like;

(*@ purpose: Закрепить имя s (до 0X, не длиннее NameLen) за процессом p (N-1: привязки задаёт
      пускач): accept имени примет только p, connect ждёт, пока p впервые примет имя.
      Закреплённое имя не меняется. "+имя" -- p станет наследником сервера имени (D-5):
      заберёт имя с разговорами и состоянием (KSvc).
    pre 20: (p >= 0) & (len(s) > 0)
    modifies: имена, память области
    example: Bind("/svc/echo", 0); Bind("+/svc/echo", 1)
*)
procedure Bind*(s: array of char; p: integer);
  var x, names: longint; k, i, f: integer;
begin
  assert((p >= 0) & (len(s) > 0), 20);
  f := 0;
  if s[0] = "+" then f := 1 end;
  k := f;
  (*@ invariant -: знаки s[f .. k) -- не 0X
      variant: len(s) - k
  *)
  while (k < len(s)) & (k - f < NameLen) & (s[k] # 0X) do inc(k) end;
  names := KXMem.Slot(KXMem.Names); x := Machine.Get64(names);
  (*@ invariant -: имена до x не совпали
      variant: -
  *)
  while (x # 0) & ~Like(x, s, f, k) do x := Machine.Get64(x) end;
  if x = 0 then
    x := KXMem.New(NameSize, KXMem.Name, 0);
    for i := f to k - 1 do Machine.Put8(x + NText + i - f, ord(s[i])) end;
    Machine.Put64(x + NLen, k - f); Machine.Put64(x, Machine.Get64(names));
    Machine.Put64(names, x)
  end;
  if f = 1 then Machine.Put64(x + NHeir, p + 2)
  elsif Machine.Get64(x + NServer) = 0 then Machine.Put64(x + NServer, p + 2)
  end
end Bind;

(*@ purpose: Имя с текстом s (до 0X, не длиннее n знаков); создать, если его нет.
    modifies: имена, память области
    example: x := Named(адрес "/svc/Counter", 128)
*)
procedure Named*(s, n: longint): longint;
  var result: longint;
begin
  result := Find(s, n, true);
  return result
end Named;

(*@ purpose: Код владельца сервера имени x (0 -- нет).
    pre 20: x # 0
    modifies: -
    example: Server(x) = KXHeap.Mine() у сервера
*)
procedure Server*(x: longint): integer;
  var result: integer;
begin
  assert(x # 0, 20);
  result := short(Machine.Get64(x + NServer));
  return result
end Server;

(*@ purpose: Код владельца наследника сервера имени x (0 -- нет, D-5).
    pre 20: x # 0
    modifies: -
    example: if Heir(x) # 0 then отдать имя end
*)
procedure Heir*(x: longint): integer;
  var result: integer;
begin
  assert(x # 0, 20);
  result := short(Machine.Get64(x + NHeir));
  return result
end Heir;

(*@ purpose: Отдать имя x наследнику вместе с блоком h (разговоры и состояние, KSvc) и
      разбудить его процесс.
    pre 20: (x # 0) & (Heir(x) >= 2)
    modifies: имена, процессы
    example: Pass(x, h) в KSvc
*)
procedure Pass*(x, h: longint);
begin
  assert((x # 0) & (Heir(x) >= 2), 20);
  Machine.Put64(x + NHand, h); Machine.Put64(x + NServer, Machine.Get64(x + NHeir));
  Machine.Put64(x + NHeir, 0);
  KProc.Signal(Server(x) - 2)
end Pass;

(*@ purpose: Наследник забирает блок, переданный с именем x (0 -- его нет: сервер кончился,
      не передав его), и перестаёт быть наследником.
    pre 20: x # 0
    modifies: имена
    example: h := Taken(x)
*)
procedure Taken*(x: longint): longint;
  var result: longint;
begin
  assert(x # 0, 20);
  result := Machine.Get64(x + NHand); Machine.Put64(x + NHand, 0);
  if Heir(x) = KXHeap.Mine() then Machine.Put64(x + NHeir, 0) end;
  return result
end Taken;

(*@ purpose: Снять имя x кончившегося сервера: закрыть ещё не принятые разговоры (клиенты
      видят закрытый канал), разбудить ждущих connect, освободить блок имени и блок,
      переданный наследнику.
    pre 20: x # 0
    modifies: каналы, задачи, процессы, память кучи, память области
    example: Drop(x) в Reap
*)
procedure Drop(x: longint);
  var k: longint;
begin
  assert(x # 0, 20);
  for k := 0 to Machine.Get64(x + NCount) - 1 do
    KXHeap.Close(Machine.Get64(x + NPending + 8 * k))
  end;
  if Machine.Get64(x + NHand) # 0 then KXMem.Release(Machine.Get64(x + NHand)) end;
  Room(x); KXMem.Release(x)
end Drop;

(*@ purpose: Уборка за кончившимся процессом с кодом владельца code (K-4): снять его имена
      (Drop; имя, у которого есть наследник, переходит к нему), освободить его объекты и
      закрыть его концы (KXHeap.Reap); наследником он больше не будет.
    pre 20: code >= 2
    modifies: имена, каналы, задачи, процессы, память кучи, память области
    example: Reap(p + 2) в KUser.Exit
*)
procedure Reap*(code: integer);
  var a, x: longint;
begin
  assert(code >= 2, 20);
  a := KXMem.Slot(KXMem.Names);
  (*@ invariant -: имена до a -- не имена code
      variant: -
  *)
  while Machine.Get64(a) # 0 do
    x := Machine.Get64(a);
    if Heir(x) = code then Machine.Put64(x + NHeir, 0) end;
    if (Server(x) = code) & (Heir(x) # 0) then Pass(x, 0); a := x
    elsif Server(x) = code then Machine.Put64(a, Machine.Get64(x)); Drop(x)
    else a := x
    end
  end;
  KXHeap.Reap(code)
end Reap;

end KChan.
