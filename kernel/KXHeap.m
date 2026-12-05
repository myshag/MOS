(*@ module: KXHeap
    kind: system
    purpose: Обменная куча (PROCESSES.md, разделы 3 и 4; docs/KERNEL.md, разделы 8 и 12):
      okc_xnew -- объект линейного указателя, okc_dispose -- освободить его со всем, чем он
      владеет; блоки каналов: okc_channel, okc_peer, okc_close (операции -- KChan). Объекты и
      каналы -- блоки общей области KXMem, видимой ядру и всем процессам; у объекта и у конца
      канала есть владелец (Own, Hold), и ядро освобождает всё, чем владел кончившийся
      процесс (Reap, K-4).
    note: Объект -- блок KXMem вида Object: заголовок 16 байт [раскладка, число элементов], за
      ним данные; линейный указатель -- адрес данных. Раскладка (её выводит okc, docs/IR.md,
      раздел 3) -- { кэш, размер элемента, байты перед элементами, число линейных указателей
      np, число концов каналов ne, смещения (i32) } -- говорит, где в каждом элементе лежат
      линейные указатели и концы каналов. Раскладка образа лежит в его памяти, а у разных
      процессов это разная память, поэтому в объекте -- общая копия раскладки (Share: блок
      KXMem вида Layout, одинаковые раскладки -- одна копия). Канал -- блок вида Channel: два
      конца по EndSize байт [адрес канала, сторона, открыт, ждущий, владелец] (значение
      конца -- его адрес; 0 -- клиент, 1 -- сервер), затем адрес таблицы переходов контракта
      (её копия -- в конце блока), число сообщений, состояние автомата и две очереди по Cap
      сообщений [номер, объект] (сторона d -- посланные стороной d), затем место
      нарушенного клиентом предусловия сервиса (V-6, KSvc: код, строка, имя модуля; код 0
      -- не было). Владелец -- код Mine
      (процесс p -- p + 2, ядро -- 1) или Transit (сообщение в пути); ждущий -- код владельца
      * Tasks + задача + 1: свою задачу будит KTask, чужой процесс -- KProc.Signal.
      Освобождение и смена владельца обходят объекты без рекурсии: стек -- блок KGc, который
      растёт вдвое; конец канала в освобождаемом объекте закрывается (Shut), и если закрыты
      оба конца, сообщения из очередей идут в тот же стек, а блок канала -- в область.
*)
module KXHeap;

import KGc, KIdle, KProc, KTask, KXMem, Machine;

const
  Head = 16;       (* заголовок объекта *)
  First = 64;      (* начальная глубина стека обхода *)
  Cap* = 16;       (* очередь канала: сообщений с каждой стороны *)
  EndSize* = 48;   (* конец канала: адрес канала +0, сторона +ESide, открыт +EOpen, *)
  ESide* = 8; EOpen* = 16; EWait* = 24;   (* ждущий +EWait, владелец +EOwner *)
  EOwner* = 32;
  CNext* = 96;     (* канал: адрес таблицы переходов контракта *)
  CMsgs* = 104;    (* число сообщений контракта *)
  CState* = 112;   (* состояние автомата (K-15) *)
  CHead* = 120;    (* начало очереди стороны d -- слово CHead + 8 * d *)
  CCount* = 136;   (* длина очереди стороны d -- слово CCount + 8 * d *)
  CQueue* = 152;   (* очередь стороны d -- CQueue + d * Cap * 16; элемент [номер, объект] *)
  CFault* = CQueue + 2 * Cap * 16;   (* нарушенное предусловие сервиса (V-6): код, *)
  CLine* = CFault + 8; CMod* = CLine + 8;   (* строка и имя модуля (до ModLen знаков) *)
  ModLen* = 32;
  ChanSize = CMod + ModLen;
  Transit* = 0FFFFH;   (* владелец сообщения в пути *)
  Tasks = 10000H;      (* ждущий: владелец * Tasks + задача + 1 *)
  Cache = 64;          (* раскладки, уже найденные в области *)

var
  stack, cap, sp: longint;           (* стек обхода: адрес блока, ёмкость, глубина *)
  keys, copies: array Cache of longint;   (* раскладка образа -> её копия в области *)

(*@ purpose: Код владельца для того, кто действует (процесс p -- p + 2, ядро -- 1).
    post 60: result >= 1
    modifies: -
    example: Mine() = 2 в первом процессе
*)
procedure Mine*(): integer;
  var result: integer;
begin
  result := KProc.Me() + 2;
  assert(result >= 1, 60);
  return result
end Mine;

(*@ purpose: Код ждущего для текущей задачи (пишется в конец или имя).
    post 60: result > 0
    modifies: -
    example: Machine.Put64(e + EWait, Waiter())
*)
procedure Waiter*(): longint;
  var result: longint;
begin
  result := Mine() * Tasks + KTask.Current() + 1;
  assert(result > 0, 60);
  return result
end Waiter;

(*@ purpose: Разбудить ждущего w (0 -- никого): свою задачу -- в очередь готовых, чужой
      процесс -- KProc.Signal.
    modifies: очередь готовых KTask, процессы
    example: Rouse(Machine.Get64(e + EWait))
*)
procedure Rouse*(w: longint);
  var code: longint;
begin
  if w # 0 then
    code := w div Tasks;
    if code = Mine() then KTask.Wake(short(w mod Tasks - 1))
    else KProc.Signal(short(code - 2))
    end
  end
end Rouse;

(*@ purpose: Изменить число живых объектов на d.
    modifies: заголовок KXMem
    example: Count(1) в New
*)
procedure Count(d: longint);
  var a: longint;
begin
  a := KXMem.Slot(KXMem.Live); Machine.Put64(a, Machine.Get64(a) + d)
end Count;

(*@ purpose: Совпадает ли копия раскладки x с раскладкой layout на n байтах (кэш -- не в
      счёт).
    pre 20: (x # 0) & (layout # 0) & (n >= 4)
    modifies: -
    example: Same(копия, @okc.layout.T, 28)
*)
procedure Same(x, layout, n: longint): boolean;
  var result: boolean; i: longint;
begin
  assert((x # 0) & (layout # 0) & (n >= 4), 20);
  result := true; i := 4;
  (*@ invariant -: байты [4, i) совпали
      variant: n - i
  *)
  while result & (i < n) do result := Machine.Get8(x + i) = Machine.Get8(layout + i); inc(i) end;
  return result
end Same;

(*@ purpose: Общая копия раскладки layout в области (нет -- создать).
    pre 20: layout # 0
    post 60: result # 0
    modifies: keys, copies, память области
    example: Share(@okc.layout.T)
*)
procedure Share(layout: longint): longint;
  var result, n, x, list: longint; h: integer;
begin
  assert(layout # 0, 20);
  h := short(layout div 8 mod Cache);
  if keys[h] = layout then result := copies[h]
  else
    n := 20 + 4 * (Machine.Get32(layout + 12) + Machine.Get32(layout + 16));
    list := KXMem.Slot(KXMem.Layouts); x := Machine.Get64(list);
    (*@ invariant -: раскладки до x не совпали
        variant: -
    *)
    while (x # 0) & ~Same(x + 8, layout, n) do x := Machine.Get64(x) end;
    if x = 0 then
      x := KXMem.New(8 + n, KXMem.Layout, 0); Machine.Copy(layout, x + 8, n);
      Machine.Put64(x, Machine.Get64(list)); Machine.Put64(list, x)
    end;
    result := x + 8; keys[h] := layout; copies[h] := result
  end;
  assert(result # 0, 60);
  return result
end Share;

(*@ purpose: okc_xnew: новый обнулённый объект n байт с раскладкой layout; владелец -- тот,
      кто действует.
    symbol: okc_xnew
    modifies: keys, copies, память области
    example: new(p) для p: linear pointer to R -- New(размер R, @okc.layout.p)
*)
procedure New*(n, layout: longint): longint;
  var result, b, esize, lead: longint;
begin
  KIdle.Enter;
  b := KXMem.New(n + Head, KXMem.Object, Mine());
  esize := Machine.Get32(layout + 4); lead := Machine.Get32(layout + 8);
  Machine.Put64(b, Share(layout));
  if (esize > 0) & (n > lead) then Machine.Put64(b + 8, (n - lead) div esize) end;
  Count(1); result := b + Head;
  KIdle.Leave;
  return result
end New;

(*@ purpose: Положить объект p в стек обхода (стек полон -- вдвое больше).
    pre 20: p # 0
    post 60: sp <= cap
    modifies: stack, cap, sp, память кучи
    example: Push(p) перед обходом
*)
procedure Push(p: longint);
  var bigger: longint;
begin
  assert(p # 0, 20);
  if sp = cap then
    if cap = 0 then cap := First end;
    bigger := KGc.New(16 * cap);
    if stack # 0 then Machine.Copy(stack, bigger, 8 * sp); KGc.Free(stack) end;
    stack := bigger; cap := 2 * cap
  end;
  Machine.Put64(stack + 8 * sp, p); inc(sp);
  assert(sp <= cap, 60)
end Push;

(*@ purpose: Конец канала e другой стороны того же канала.
    pre 20: e # 0
    modifies: -
    example: Peer(клиентский конец) -- серверный конец
*)
procedure Peer*(e: longint): longint;
  var result: longint;
begin
  assert(e # 0, 20);
  result := Machine.Get64(e) + EndSize * (1 - Machine.Get64(e + ESide));
  return result
end Peer;

(*@ purpose: Разбудить того, кто ждёт на конце e.
    pre 20: e # 0
    modifies: очередь готовых KTask, процессы
    example: Wake(Peer(e)) -- собеседник мог ждать сообщения
*)
procedure Wake*(e: longint);
begin
  assert(e # 0, 20);
  Rouse(Machine.Get64(e + EWait))
end Wake;

(*@ purpose: Конец e получает владельца code.
    pre 20: (e # 0) & (code >= 1)
    modifies: каналы
    example: Hold(s, Mine()) -- accept
*)
procedure Hold*(e: longint; code: integer);
begin
  assert((e # 0) & (code >= 1), 20);
  Machine.Put64(e + EOwner, code)
end Hold;

(*@ purpose: Освободить канал ch, у которого закрыты оба конца: сообщения из очередей -- в
      стек обхода, блок -- в область.
    pre 20: ch # 0
    modifies: stack, cap, sp, память кучи, память области
    example: Release(ch) в Shut
*)
procedure Release(ch: longint);
  var d, k, q, h: longint;
begin
  assert(ch # 0, 20);
  for d := 0 to 1 do
    q := ch + CQueue + d * Cap * 16; h := Machine.Get64(ch + CHead + 8 * d);
    for k := 0 to Machine.Get64(ch + CCount + 8 * d) - 1 do
      Push(Machine.Get64(q + 16 * ((h + k) mod Cap) + 8))
    end
  end;
  KXMem.Release(ch)
end Release;

(*@ purpose: Закрыть конец e (0 или закрытый -- ничего): разбудить собеседника; если закрыт и
      его конец, освободить канал (Release).
    modifies: каналы, stack, cap, sp, очередь готовых KTask, процессы, память кучи
    example: Shut(конец в поле освобождаемого объекта)
*)
procedure Shut(e: longint);
  var y: longint;
begin
  if (e # 0) & (Machine.Get64(e + EOpen) # 0) then
    y := Peer(e);
    Machine.Put64(e + EOpen, 0); Machine.Put64(e + EWait, 0);
    Wake(y);
    if Machine.Get64(y + EOpen) = 0 then Release(Machine.Get64(e)) end
  end
end Shut;

(*@ purpose: Элемент по адресу el с раскладкой layout: линейные указатели -- в стек обхода;
      концы каналов -- закрыть (code = 0) или отдать владельцу code.
    pre 20: code >= 0
    modifies: stack, cap, sp, каналы, очередь готовых KTask, процессы, память кучи
    example: Element(адрес записи, раскладка, 0)
*)
procedure Element(el, layout: longint; code: integer);
  var np, ne, k, v: longint;
begin
  assert(code >= 0, 20);
  np := Machine.Get32(layout + 12); ne := Machine.Get32(layout + 16);
  for k := 0 to np + ne - 1 do
    v := Machine.Get64(el + Machine.Get32(layout + 20 + 4 * k));
    if v = 0 then
    elsif k < np then Push(v)
    elsif code = 0 then Shut(v)
    else Hold(v, code)
    end
  end
end Element;

(*@ purpose: Объекты стека обхода выше base со всем, чем они владеют: освободить (code = 0)
      или отдать владельцу code.
    pre 20: (base >= 0) & (base <= sp) & (code >= 0)
    post 60: sp = base
    modifies: stack, cap, sp, каналы, очередь готовых KTask, процессы, память кучи, память
      области
    example: Drain(base, 0) после Push или Shut
*)
procedure Drain(base: longint; code: integer);
  var q, b, layout, i, n, esize, lead: longint;
begin
  assert((base >= 0) & (base <= sp) & (code >= 0), 20);
  (*@ invariant -: объекты, снятые со стека выше base, обработаны
      variant: -
  *)
  while sp > base do
    dec(sp); q := Machine.Get64(stack + 8 * sp); b := q - Head;
    layout := Machine.Get64(b); n := Machine.Get64(b + 8);
    esize := Machine.Get32(layout + 4); lead := Machine.Get32(layout + 8);
    for i := 0 to n - 1 do Element(q + lead + i * esize, layout, code) end;
    if code = 0 then KXMem.Release(b); Count(-1) else KXMem.Give(b, code) end
  end;
  assert(sp = base, 60)
end Drain;

(*@ purpose: okc_dispose: освободить объект p со всем, чем он владеет; концы каналов в нём
      закрыть.
    symbol: okc_dispose
    modifies: stack, cap, sp, каналы, очередь готовых KTask, процессы, память кучи, память
      области
    example: dispose(l) для списка из миллиона узлов -- цикл, а не рекурсия
*)
procedure Dispose*(p: longint);
  var base: longint;
begin
  KIdle.Enter;
  if p # 0 then base := sp; Push(p); Drain(base, 0) end;
  KIdle.Leave
end Dispose;

(*@ purpose: Объект p со всем, чем он владеет, и концы каналов в нём получают владельца code
      (send -- Transit, receive -- Mine()).
    pre 20: code >= 1
    modifies: stack, cap, sp, каналы, память кучи, память области
    example: Own(p, Transit) -- сообщение ушло в очередь канала
*)
procedure Own*(p: longint; code: integer);
  var base: longint;
begin
  assert(code >= 1, 20);
  if p # 0 then base := sp; Push(p); Drain(base, code) end
end Own;

(*@ purpose: okc_close: закрыть конец e (dispose конца канала); если закрыты оба конца,
      освободить канал с сообщениями в очередях.
    symbol: okc_close
    modifies: stack, cap, sp, каналы, очередь готовых KTask, процессы, память кучи, память
      области
    example: dispose(c) для c: client of P
*)
procedure Close*(e: longint);
  var base: longint;
begin
  KIdle.Enter;
  base := sp; Shut(e); Drain(base, 0);
  KIdle.Leave
end Close;

(*@ purpose: okc_channel: новый канал с контрактом c (описатель @okc.contract.T: число
      состояний, число сообщений, таблица переходов, отпечаток; таблица копируется в блок
      канала); результат -- клиентский конец, серверный -- Peer. Владелец обоих концов --
      тот, кто действует.
    symbol: okc_channel
    pre 20: c # 0
    modifies: память области
    example: channel(c, s) -- c := Channel(@okc.contract.T); s := Peer(c)
*)
procedure Channel*(c: longint): longint;
  var result, k, n: longint;
begin
  assert(c # 0, 20);
  KIdle.Enter;
  n := 4 * Machine.Get32(c) * Machine.Get32(c + 4);
  result := KXMem.New(ChanSize + n, KXMem.Channel, 0);
  for k := 0 to 1 do
    Machine.Put64(result + EndSize * k, result); Machine.Put64(result + EndSize * k + ESide, k);
    Machine.Put64(result + EndSize * k + EOpen, 1); Hold(result + EndSize * k, Mine())
  end;
  Machine.Copy(Machine.Get64(c + 8), result + ChanSize, n);
  Machine.Put64(result + CNext, result + ChanSize);
  Machine.Put64(result + CMsgs, Machine.Get32(c + 4));
  KIdle.Leave;
  return result
end Channel;

(*@ purpose: okc_peer: другой конец канала (channel(c, s): s -- Peer(c)).
    symbol: okc_peer
    pre 20: e # 0
    modifies: -
    example: s := Other(c)
*)
procedure Other(e: longint): longint;
  var result: longint;
begin
  assert(e # 0, 20);
  KIdle.Enter;
  result := Peer(e);
  KIdle.Leave;
  return result
end Other;

(*@ purpose: Закрыть открытые концы канала ch, которыми владеет code, и освободить то, что
      освободилось вместе с ними.
    pre 20: (ch # 0) & (code >= 1)
    modifies: stack, cap, sp, каналы, очередь готовых KTask, процессы, память кучи, память
      области
    example: Ends(ch, 2) в Reap
*)
procedure Ends(ch: longint; code: integer);
  var k, e, base: longint;
begin
  assert((ch # 0) & (code >= 1), 20);
  base := sp;
  for k := 0 to 1 do
    e := ch + EndSize * k;
    if (KXMem.Kind(ch) = KXMem.Channel) & (Machine.Get64(e + EOwner) = code) then Shut(e) end
  end;
  Drain(base, 0)
end Ends;

(*@ purpose: Уборка за кончившимся процессом с кодом code (K-4): освободить его объекты (без
      обхода: вложенные -- тоже его) и буферы драйвера (KXMem.Buffer), закрыть его концы
      каналов; собеседники видят закрытый канал, сообщения в пути остаются получателям.
    pre 20: code >= 2
    modifies: stack, cap, sp, каналы, очередь готовых KTask, процессы, память кучи, память
      области
    example: Reap(p + 2) в конце процесса p
*)
procedure Reap*(code: integer);
  var p, next: longint;
begin
  assert(code >= 2, 20);
  p := KXMem.First();
  (*@ invariant -: блоки до p обработаны
      variant: -
  *)
  while p # 0 do
    next := KXMem.Next(p);
    if (KXMem.Kind(p) = KXMem.Object) & (KXMem.Owner(p) = code) then
      KXMem.Release(p); Count(-1)
    elsif (KXMem.Kind(p) = KXMem.Buffer) & (KXMem.Owner(p) = code) then KXMem.Release(p)
    elsif KXMem.Kind(p) = KXMem.Channel then Ends(p, code)
    end;
    p := next
  end
end Reap;

(*@ purpose: Число живых объектов обменной кучи.
    modifies: -
    example: Live() = 0 после dispose всех объектов
*)
procedure Live*(): longint;
  var result: longint;
begin
  result := Machine.Get64(KXMem.Slot(KXMem.Live));
  return result
end Live;

end KXHeap.
