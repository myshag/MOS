(*@ module: KXHeap
    kind: system
    purpose: Обменная куча ядра (PROCESSES.md, разделы 3 и 4; docs/KERNEL.md, раздел 8):
      okc_xnew -- объект линейного указателя, okc_dispose -- освободить его со всем, чем он
      владеет; блоки каналов: okc_channel, okc_peer, okc_close (операции -- KChan).
    note: Объект -- закреплённый блок кучи KGc (сборщик его не трогает): заголовок 16 байт
      [адрес раскладки @okc.layout.T, число элементов], за ним данные; линейный указатель --
      адрес данных. Объект самоописывающий: раскладка (её выводит okc, docs/IR.md, раздел 3)
      -- { кэш, размер элемента, байты перед элементами, число линейных указателей np, число
      концов каналов ne, смещения (i32) } -- говорит, где в каждом элементе лежат линейные
      указатели и концы каналов. Канал -- тоже закреплённый блок: два конца по EndSize байт
      [адрес канала, сторона, открыт, ждущая задача + 1] (значение конца -- его адрес; 0 --
      клиент, 1 -- сервер), затем таблица переходов контракта, число сообщений, состояние
      автомата и две очереди по Cap сообщений [номер, объект] (сторона d -- посланные
      стороной d). Освобождение обходит объекты без рекурсии: стек -- блок KGc, который растёт
      вдвое; конец канала в объекте закрывается (Shut), и если закрыты оба конца, сообщения
      из очередей идут в тот же стек, а блок канала -- в кучу. Владельцев (процессов) пока
      нет: ядро -- одно адресное пространство (шаг 5).
*)
module KXHeap;

import KGc, KTask, Machine;

const
  Head = 16;       (* заголовок объекта *)
  First = 64;      (* начальная глубина стека обхода *)
  Cap* = 16;       (* очередь канала: сообщений с каждой стороны *)
  EndSize* = 32;   (* конец канала: адрес канала +0, сторона +ESide, открыт +EOpen, *)
  ESide* = 8; EOpen* = 16; EWait* = 24;   (* ждущая задача + 1 (0 -- нет) +EWait *)
  CNext* = 64;     (* канал: адрес таблицы переходов контракта *)
  CMsgs* = 72;     (* число сообщений контракта *)
  CState* = 80;    (* состояние автомата (K-15) *)
  CHead* = 88;     (* начало очереди стороны d -- слово CHead + 8 * d *)
  CCount* = 104;   (* длина очереди стороны d -- слово CCount + 8 * d *)
  CQueue* = 120;   (* очередь стороны d -- CQueue + d * Cap * 16; элемент [номер, объект] *)
  ChanSize = CQueue + 2 * Cap * 16;

var
  stack, cap, sp: longint;           (* стек обхода: адрес блока, ёмкость, глубина *)
  live: longint;                     (* живые объекты *)

(*@ purpose: okc_xnew: новый обнулённый объект n байт с раскладкой layout.
    symbol: okc_xnew
    modifies: live, память кучи
    example: new(p) для p: linear pointer to R -- New(размер R, @okc.layout.p)
*)
procedure New(n, layout: longint): longint;
  var result, b, esize, lead: longint;
begin
  b := KGc.New(n + Head);
  esize := Machine.Get32(layout + 4); lead := Machine.Get32(layout + 8);
  Machine.Put64(b, layout);
  if (esize > 0) & (n > lead) then Machine.Put64(b + 8, (n - lead) div esize) end;
  inc(live); result := b + Head;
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

(*@ purpose: Разбудить задачу, которая ждёт на конце e.
    pre 20: e # 0
    modifies: очередь готовых KTask
    example: Wake(Peer(e)) -- собеседник мог ждать сообщения
*)
procedure Wake*(e: longint);
  var w: longint;
begin
  assert(e # 0, 20);
  w := Machine.Get64(e + EWait);
  if w # 0 then KTask.Wake(short(w - 1)) end
end Wake;

(*@ purpose: Освободить канал ch, у которого закрыты оба конца: сообщения из очередей -- в
      стек обхода, блок -- в кучу.
    pre 20: ch # 0
    modifies: stack, cap, sp, память кучи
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
  KGc.Free(ch)
end Release;

(*@ purpose: Закрыть конец e (0 или закрытый -- ничего): разбудить собеседника; если закрыт и
      его конец, освободить канал (Release).
    modifies: каналы, stack, cap, sp, очередь готовых KTask, память кучи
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

(*@ purpose: Элемент по адресу el с раскладкой layout: линейные указатели -- в стек обхода,
      концы каналов -- закрыть.
    modifies: stack, cap, sp, каналы, очередь готовых KTask, память кучи
    example: Element(адрес записи, раскладка)
*)
procedure Element(el, layout: longint);
  var np, ne, k, v: longint;
begin
  np := Machine.Get32(layout + 12); ne := Machine.Get32(layout + 16);
  for k := 0 to np + ne - 1 do
    v := Machine.Get64(el + Machine.Get32(layout + 20 + 4 * k));
    if v = 0 then
    elsif k < np then Push(v)
    else Shut(v)
    end
  end
end Element;

(*@ purpose: Освободить объекты стека обхода выше base со всем, чем они владеют.
    pre 20: (base >= 0) & (base <= sp)
    post 60: sp = base
    modifies: stack, cap, sp, live, каналы, очередь готовых KTask, память кучи
    example: Drain(base) после Push или Shut
*)
procedure Drain(base: longint);
  var q, b, layout, i, n, esize, lead: longint;
begin
  assert((base >= 0) & (base <= sp), 20);
  (*@ invariant -: объекты, снятые со стека выше base, освобождены
      variant: -
  *)
  while sp > base do
    dec(sp); q := Machine.Get64(stack + 8 * sp); b := q - Head;
    layout := Machine.Get64(b); n := Machine.Get64(b + 8);
    esize := Machine.Get32(layout + 4); lead := Machine.Get32(layout + 8);
    for i := 0 to n - 1 do Element(q + lead + i * esize, layout) end;
    KGc.Free(b); dec(live)
  end;
  assert(sp = base, 60)
end Drain;

(*@ purpose: okc_dispose: освободить объект p со всем, чем он владеет; концы каналов в нём
      закрыть.
    symbol: okc_dispose
    modifies: stack, cap, sp, live, каналы, очередь готовых KTask, память кучи
    example: dispose(l) для списка из миллиона узлов -- цикл, а не рекурсия
*)
procedure Dispose*(p: longint);
  var base: longint;
begin
  if p # 0 then base := sp; Push(p); Drain(base) end
end Dispose;

(*@ purpose: okc_close: закрыть конец e (dispose конца канала); если закрыты оба конца,
      освободить канал с сообщениями в очередях.
    symbol: okc_close
    modifies: stack, cap, sp, live, каналы, очередь готовых KTask, память кучи
    example: dispose(c) для c: client of P
*)
procedure Close*(e: longint);
  var base: longint;
begin
  base := sp; Shut(e); Drain(base)
end Close;

(*@ purpose: okc_channel: новый канал с контрактом c (описатель @okc.contract.T: число
      состояний, число сообщений, таблица переходов, отпечаток); результат -- клиентский
      конец, серверный -- Peer.
    symbol: okc_channel
    pre 20: c # 0
    modifies: память кучи
    example: channel(c, s) -- c := Channel(@okc.contract.T); s := Peer(c)
*)
procedure Channel*(c: longint): longint;
  var result, k: longint;
begin
  assert(c # 0, 20);
  result := KGc.New(ChanSize);
  for k := 0 to 1 do
    Machine.Put64(result + EndSize * k, result); Machine.Put64(result + EndSize * k + ESide, k);
    Machine.Put64(result + EndSize * k + EOpen, 1)
  end;
  Machine.Put64(result + CNext, Machine.Get64(c + 8));
  Machine.Put64(result + CMsgs, Machine.Get32(c + 4));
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
  result := Peer(e);
  return result
end Other;

(*@ purpose: Число живых объектов обменной кучи.
    modifies: -
    example: Live() = 0 после dispose всех объектов
*)
procedure Live*(): longint;
  var result: longint;
begin
  result := live;
  return result
end Live;

end KXHeap.
