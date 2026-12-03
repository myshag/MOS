(*@ module: KXHeap
    kind: system
    purpose: Обменная куча ядра (PROCESSES.md, раздел 3; docs/KERNEL.md, раздел 8):
      okc_xnew -- объект линейного указателя, okc_dispose -- освободить его со всем, чем он
      владеет.
    note: Объект -- закреплённый блок кучи KGc (сборщик его не трогает): заголовок 16 байт
      [адрес раскладки @okc.layout.T, число элементов], за ним данные; линейный указатель --
      адрес данных. Объект самоописывающий: раскладка (её выводит okc, docs/IR.md, раздел 3)
      -- { кэш, размер элемента, байты перед элементами, число линейных указателей np, число
      концов каналов ne, смещения (i32) } -- говорит, где в каждом элементе лежат линейные
      указатели и концы каналов. Освобождение обходит объекты без рекурсии: стек -- блок
      KGc, который растёт вдвое. Концы каналов закрывает обработчик closer (его ставит модуль
      каналов, шаг 4); без него концов быть не может. Владельцев (процессов) пока нет: ядро --
      одно адресное пространство (шаг 5).
*)
module KXHeap;

import KGc, Machine;

const
  Head = 16;       (* заголовок объекта *)
  First = 64;      (* начальная глубина стека обхода *)

type Closer* = procedure (e: longint);

var
  closer: Closer;                    (* закрыть конец канала *)
  stack, cap, sp: longint;           (* стек обхода: адрес блока, ёмкость, глубина *)
  live: longint;                     (* живые объекты *)

(*@ purpose: Обработчик, который закрывает конец канала при освобождении объекта.
    modifies: closer
    example: SetCloser(KChan.Close)
*)
procedure SetCloser*(c: Closer);
begin
  closer := c
end SetCloser;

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

(*@ purpose: Элемент по адресу el с раскладкой layout: линейные указатели -- в стек обхода,
      концы каналов -- закрыть.
    modifies: stack, cap, sp, память кучи, каналы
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
    else closer(v)
    end
  end
end Element;

(*@ purpose: okc_dispose: освободить объект p со всем, чем он владеет; концы каналов в нём
      закрыть. Обработчик closer может снова вызвать Dispose (сообщения в очереди канала).
    symbol: okc_dispose
    modifies: stack, cap, sp, live, память кучи, каналы
    example: dispose(l) для списка из миллиона узлов -- цикл, а не рекурсия
*)
procedure Dispose*(p: longint);
  var base, q, b, layout, i, n, esize, lead: longint;
begin
  if p # 0 then
    base := sp; Push(p);
    (*@ invariant -: объекты, снятые со стека выше base, освобождены
        variant: -
    *)
    while sp > base do
      dec(sp); q := Machine.Get64(stack + 8 * sp); b := q - Head;
      layout := Machine.Get64(b); n := Machine.Get64(b + 8);
      esize := Machine.Get32(layout + 4); lead := Machine.Get32(layout + 8);
      for i := 0 to n - 1 do Element(q + lead + i * esize, layout) end;
      KGc.Free(b); dec(live)
    end
  end
end Dispose;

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
