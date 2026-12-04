(*@ module: KGc
    kind: system
    purpose: Куча ядра с точным сборщиком (docs/KERNEL.md, раздел 7): okc_gcnew -- объекты
      обычных указателей, okc_new -- закреплённые блоки, которые сборщик не трогает (их
      возвращает Free).
    note: Память [lo, limit) даёт KMem.Region. Блоки идут подряд от lo до top: заголовок 16
      байт (слово 0 -- размер блока, кратный 16, плюс флаги Marked, Vacant, Pinned; слово 1 --
      описатель типа или следующий свободный блок), за ним данные. Указатель Оберона -- адрес
      данных. Свободные блоки до Small байт -- в списках по размеру (free), большие -- в
      одном списке (large); новый блок берётся из списка своего размера, затем из большого
      списка с делением, затем от top. Сборка -- когда с прошлой выделено больше threshold
      байт или места нет. Пометка начинается с корней, которые генерирует okc (docs/IR.md,
      раздел 3): roots -- адрес @okc.gc = [вершина теневого стека, таблица глобальных
      переменных]; кадр -- [предыдущий, число ячеек S, адрес ячеек, число троек V, V троек
      (адрес, описатель, число элементов)]; запись таблицы -- такая же тройка. Описатель --
      [размер элемента, байты заголовка длин, число троек n, n троек (смещение, число,
      шаг)]. Помеченные блоки с описателем идут в стек пометки; если он переполнился, куча
      просматривается заново, пока переполнений нет. Затем проход по куче: непомеченные
      блоки и соседние свободные сливаются; свободный хвост опускает top. У каждой задачи
      свой теневой стек: вершину текущей держит @okc.gc, вершины остальных -- таблица,
      которую даёт KTask (Stacks).
*)
module KGc;

import KMem, Machine;

const
  Hdr = 16;           (* заголовок блока *)
  Small = 1024;       (* наибольший блок в списках по размеру *)
  Marked = 1; Vacant = 2; Pinned = 4;
  Stack = 4096;       (* глубина стека пометки *)
  MinGap = 1000000H;  (* выделение между сборками -- не меньше 16 МиБ *)

var
  lo, top, limit: longint;          (* куча [lo, limit), блоки -- [lo, top); lo = 0 -- нет *)
  roots: longint;                   (* адрес @okc.gc; 0 -- okc_gcnew ещё не вызывали *)
  stacks, nstacks: longint;         (* вершины теневых стеков остальных задач (KTask) *)
  free: array Small div Hdr + 1 of longint;
  large: longint;
  allocated, threshold, live, count: longint;
  marks: array Stack of longint;
  sp: integer;
  overflow: boolean;

(*@ purpose: Настроить кучу: память у KMem.
    modifies: lo, top, limit, free, large, allocated, threshold, live, count, sp, overflow
    example: Init при первом выделении
*)
procedure Init;
  var i: integer;
begin
  KMem.Region(lo, limit);
  lo := (lo + Hdr - 1) div Hdr * Hdr; top := lo;
  for i := 0 to len(free) - 1 do free[i] := 0 end;
  large := 0; allocated := 0; threshold := MinGap; live := 0; count := 0;
  sp := 0; overflow := false
end Init;

(*@ purpose: Флаг f (Marked, Vacant или Pinned) в слове заголовка w.
    pre 20: (f = Marked) or (f = Vacant) or (f = Pinned)
    modifies: -
    example: Has(32 + Vacant, Vacant) -- истина
*)
procedure Has(w: longint; f: integer): boolean;
  var result: boolean;
begin
  assert((f = Marked) or (f = Vacant) or (f = Pinned), 20);
  result := w div f mod 2 = 1;
  return result
end Has;

(*@ purpose: Вернуть блок b из n байт в список свободных.
    pre 20: (b >= lo) & (b mod Hdr = 0) & (n >= Hdr) & (n mod Hdr = 0)
    modifies: free, large, память блока
    example: Release(b, 48) -- в список free[3]
*)
procedure Release(b, n: longint);
begin
  assert((b >= lo) & (b mod Hdr = 0) & (n >= Hdr) & (n mod Hdr = 0), 20);
  Machine.Put64(b, n + Vacant);
  if n <= Small then
    Machine.Put64(b + 8, free[n div Hdr]); free[n div Hdr] := b
  else Machine.Put64(b + 8, large); large := b
  end
end Release;

(*@ purpose: Блок n байт из большого списка (первый подходящий, остаток -- обратно); 0 --
      нет такого.
    pre 20: (n >= Hdr) & (n mod Hdr = 0)
    post 60: (result = 0) or (result >= lo) & (result + n <= top)
    modifies: free, large, память блоков
    example: Fit(64) из блока 4096 байт -- его начало, остаток 4032 -- в списке
*)
procedure Fit(n: longint): longint;
  var result, prev, b, bytes: longint;
begin
  assert((n >= Hdr) & (n mod Hdr = 0), 20);
  result := 0; prev := 0; b := large;
  (*@ invariant -: блоки списка до b меньше n
      variant: -
  *)
  while (result = 0) & (b # 0) do
    bytes := Machine.Get64(b) - Vacant;
    if bytes >= n then
      result := b;
      if prev = 0 then large := Machine.Get64(b + 8)
      else Machine.Put64(prev + 8, Machine.Get64(b + 8))
      end;
      if bytes > n then Release(b + n, bytes - n) end
    else prev := b; b := Machine.Get64(b + 8)
    end
  end;
  assert((result = 0) or (result >= lo) & (result + n <= top), 60);
  return result
end Fit;

(*@ purpose: Свободный блок n байт: из списка своего размера, из большого списка (с
      делением), от top; 0 -- места нет.
    pre 20: (n >= 2 * Hdr) & (n mod Hdr = 0)
    post 60: (result = 0) or (result >= lo) & (result + n <= top)
    modifies: free, large, top, память блоков
    example: Take(32) -- блок на 16 байт данных
*)
procedure Take(n: longint): longint;
  var result: longint;
begin
  assert((n >= 2 * Hdr) & (n mod Hdr = 0), 20);
  result := 0;
  if (n <= Small) & (free[n div Hdr] # 0) then
    result := free[n div Hdr]; free[n div Hdr] := Machine.Get64(result + 8)
  else
    result := Fit(n);
    if (result = 0) & (n <= limit - top) then result := top; top := top + n end
  end;
  assert((result = 0) or (result >= lo) & (result + n <= top), 60);
  return result
end Take;

(*@ purpose: Пометить объект указателя v (если это объект кучи) и, если в нём есть
      указатели, положить его блок в стек пометки (полон -- overflow).
    modifies: память заголовков, marks, sp, overflow
    example: Mark(0) -- ничего
*)
procedure Mark(v: longint);
  var b, w: longint;
begin
  if (v >= lo + Hdr) & (v < top) & (v mod Hdr = 0) then
    b := v - Hdr; w := Machine.Get64(b);
    if ~Has(w, Marked) & ~Has(w, Vacant) then
      Machine.Put64(b, w + Marked);
      if Machine.Get64(b + 8) = 0 then (* указателей нет *)
      elsif sp < Stack then marks[sp] := b; inc(sp)
      else overflow := true
      end
    end
  end
end Mark;

(*@ purpose: Пометить n указателей по адресам a, a + step, ...
    pre 20: n >= 0
    modifies: память заголовков, marks, sp, overflow
    example: Run(a, 3, 8) -- три указателя подряд
*)
procedure Run(a, n, step: longint);
  var i: longint;
begin
  assert(n >= 0, 20);
  i := 0;
  (*@ invariant -: указатели 0 .. i - 1 помечены
      variant: n - i
  *)
  while i < n do Mark(Machine.Get64(a + i * step)); inc(i) end
end Run;

(*@ purpose: Пометить указатели в n элементах по адресу a, описанных описателем desc
      (0 -- указателей нет).
    pre 20: n >= 0
    modifies: память заголовков, marks, sp, overflow
    example: Scan(адрес переменной, описатель её типа, 1)
*)
procedure Scan(a, desc, n: longint);
  var bytes, triples, e, t, d: longint;
begin
  assert(n >= 0, 20);
  if (desc # 0) & (a # 0) then
    bytes := Machine.Get64(desc); triples := Machine.Get64(desc + 16); e := 0;
    (*@ invariant -: элементы 0 .. e - 1 просмотрены
        variant: n - e
    *)
    while e < n do
      t := 0;
      (*@ invariant -: тройки 0 .. t - 1 элемента e просмотрены
          variant: triples - t
      *)
      while t < triples do
        d := desc + 24 + 24 * t;
        Run(a + e * bytes + Machine.Get64(d), Machine.Get64(d + 8), Machine.Get64(d + 16));
        inc(t)
      end;
      inc(e)
    end
  end
end Scan;

(*@ purpose: Пометить указатели в объекте блока b с описателем: число элементов --
      произведение длин из заголовка данных (у открытого массива).
    pre 20: (b >= lo) & (b < top) & (Machine.Get64(b + 8) # 0)
    modifies: память заголовков, marks, sp, overflow
    example: Object(блок записи с полем-указателем)
*)
procedure Object(b: longint);
  var desc, p, n, k, dims: longint;
begin
  assert((b >= lo) & (b < top) & (Machine.Get64(b + 8) # 0), 20);
  desc := Machine.Get64(b + 8); p := b + Hdr; dims := Machine.Get64(desc + 8) div 8;
  n := 1; k := 0;
  (*@ invariant -: n -- произведение длин 0 .. k - 1
      variant: dims - k
  *)
  while k < dims do n := n * Machine.Get64(p + 8 * k); inc(k) end;
  Scan(p + 8 * dims, desc, n)
end Object;

(*@ purpose: Просмотреть объекты из стека пометки, пока он не опустеет.
    modifies: память заголовков, marks, sp, overflow
    example: Drain после пометки корней
*)
procedure Drain;
begin
  (*@ invariant -: объекты, снятые со стека, просмотрены
      variant: -
  *)
  while sp > 0 do dec(sp); Object(marks[sp]) end
end Drain;

(*@ purpose: Пометить кадры теневого стека от вершины f (0 -- пустой стек).
    modifies: память заголовков, marks, sp, overflow
    example: Frames(Machine.Get64(roots)) -- стек текущей задачи
*)
procedure Frames(f: longint);
  var k, n: longint;
begin
  (*@ invariant -: кадры до f помечены
      variant: -
  *)
  while f # 0 do
    Run(Machine.Get64(f + 16), Machine.Get64(f + 8), 8);
    n := Machine.Get64(f + 24);
    for k := 0 to n - 1 do
      Scan(Machine.Get64(f + 32 + 24 * k), Machine.Get64(f + 40 + 24 * k),
        Machine.Get64(f + 48 + 24 * k))
    end;
    Drain; f := Machine.Get64(f)
  end
end Frames;

(*@ purpose: Пометить корни: кадры теневого стека текущей задачи и остальных (Stacks),
      глобальные переменные.
    pre 20: roots # 0
    modifies: память заголовков, marks, sp, overflow
    example: Roots в начале сборки
*)
procedure Roots;
  var g, k, n: longint;
begin
  assert(roots # 0, 20);
  Frames(Machine.Get64(roots));
  for k := 0 to nstacks - 1 do Frames(Machine.Get64(stacks + 8 * k)) end;
  g := Machine.Get64(roots + 8); n := Machine.Get64(g);
  for k := 0 to n - 1 do
    Scan(Machine.Get64(g + 8 + 24 * k), Machine.Get64(g + 16 + 24 * k),
      Machine.Get64(g + 24 + 24 * k));
    Drain
  end
end Roots;

(*@ purpose: После переполнения стека пометки: просмотреть все помеченные объекты с
      описателем, пока переполнений нет.
    modifies: память заголовков, marks, sp, overflow
    example: Rescan -- обычно ни одного прохода
*)
procedure Rescan;
  var b, w: longint;
begin
  (*@ invariant -: после последнего прохода переполнений не было, если ~overflow
      variant: -
  *)
  while overflow do
    overflow := false; b := lo;
    (*@ invariant -: помеченные объекты до b просмотрены
        variant: top - b
    *)
    while b < top do
      w := Machine.Get64(b);
      if Has(w, Marked) & (Machine.Get64(b + 8) # 0) then Object(b); Drain end;
      b := b + w - w mod Hdr
    end
  end
end Rescan;

(*@ purpose: Проход по куче: снять пометки, собрать свободные и непомеченные блоки в
      слитые свободные, свободный хвост -- опустить top; live -- байты живых блоков.
    modifies: память блоков, free, large, top, live
    example: Sweep после пометки
*)
procedure Sweep;
  var b, w, bytes, run, i: longint;
begin
  for i := 0 to len(free) - 1 do free[i] := 0 end;
  large := 0; live := 0; b := lo; run := 0;
  (*@ invariant -: блоки до b разобраны; [run, b) -- свободная полоса, если run # 0
      variant: top - b
  *)
  while b < top do
    w := Machine.Get64(b); bytes := w - w mod Hdr;
    if Has(w, Marked) or Has(w, Pinned) & ~Has(w, Vacant) then
      if Has(w, Marked) then Machine.Put64(b, w - Marked) end;
      live := live + bytes;
      if run # 0 then Release(run, b - run); run := 0 end
    elsif run = 0 then run := b
    end;
    b := b + bytes
  end;
  if run # 0 then top := run end
end Sweep;

(*@ purpose: Таблица вершин теневых стеков задач, которые сейчас не выполняются: n слов по
      адресу table (0 -- задачи нет или она выполняется; KTask).
    pre 20: (n >= 0) & ((n = 0) or (table # 0))
    modifies: stacks, nstacks
    example: Stacks(Machine.Adr(tops), len(tops))
*)
procedure Stacks*(table, n: longint);
begin
  assert((n >= 0) & ((n = 0) or (table # 0)), 20);
  stacks := table; nstacks := n
end Stacks;

(*@ purpose: Собрать мусор (если корни известны): пометка, проход; новый порог -- не меньше
      живых байтов.
    modifies: память кучи, free, large, top, live, threshold, allocated, count, marks, sp,
      overflow
    example: Collect -- после него Live() -- байты живых объектов
*)
procedure Collect*;
begin
  if (lo # 0) & (roots # 0) then
    sp := 0; overflow := false;
    Roots; Drain; Rescan; Sweep;
    threshold := live; if threshold < MinGap then threshold := MinGap end;
    allocated := 0; inc(count)
  end
end Collect;

(*@ purpose: Новый обнулённый блок для n байт данных с описателем desc; pinned --
      закреплённый (не собирается и не просматривается). Нет места и после сборки --
      KMem.OutOfMemory.
    pre 20: n >= 0
    post 60: (result > lo) & (result mod Hdr = 0)
    modifies: память кучи и её переменные
    example: Alloc(24, 0, false) -- данные 32 байта
*)
procedure Alloc(n, desc: longint; pinned: boolean): longint;
  var result, bytes, b: longint;
begin
  assert(n >= 0, 20);
  if lo = 0 then Init end;
  if (n > limit - lo) then KMem.OutOfMemory end;
  bytes := Hdr + (n + Hdr - 1) div Hdr * Hdr;
  if bytes = Hdr then bytes := 2 * Hdr end;
  if allocated > threshold then Collect end;
  b := Take(bytes);
  if b = 0 then Collect; b := Take(bytes) end;
  if b = 0 then KMem.OutOfMemory end;
  if pinned then Machine.Put64(b, bytes + Pinned) else Machine.Put64(b, bytes) end;
  Machine.Put64(b + 8, desc);
  Machine.Fill(b + Hdr, bytes - Hdr, 0);
  allocated := allocated + bytes; result := b + Hdr;
  assert((result > lo) & (result mod Hdr = 0), 60);
  return result
end Alloc;

(*@ purpose: okc_gcnew: объект n байт с описателем типа desc; roots -- адрес корней @okc.gc.
    symbol: okc_gcnew
    modifies: память кучи и её переменные
    example: new(p) -- GcNew(размер записи, описатель, @okc.gc)
*)
procedure GcNew(n, desc, r: longint): longint;
  var result: longint;
begin
  roots := r;
  result := Alloc(n, desc, false);
  return result
end GcNew;

(*@ purpose: okc_new: закреплённый блок n байт (окружения задач, объекты рантайма, обменная
      куча KXHeap); вернуть его в кучу может только Free.
    symbol: okc_new
    modifies: память кучи и её переменные
    example: New(16)
*)
procedure New*(n: longint): longint;
  var result: longint;
begin
  result := Alloc(n, 0, true);
  return result
end New;

(*@ purpose: Вернуть в кучу закреплённый блок с данными по адресу p (результат New).
    pre 20: (p > lo) & (p < top) & (p mod Hdr = 0)
    pre 21: Has(Machine.Get64(p - Hdr), Pinned) & ~Has(Machine.Get64(p - Hdr), Vacant)
    modifies: free, large, память блока
    example: Free(New(16))
*)
procedure Free*(p: longint);
  var w: longint;
begin
  assert((p > lo) & (p < top) & (p mod Hdr = 0), 20);
  assert(Has(Machine.Get64(p - Hdr), Pinned) & ~Has(Machine.Get64(p - Hdr), Vacant), 21);
  w := Machine.Get64(p - Hdr);
  Release(p - Hdr, w - w mod Hdr)
end Free;

(*@ purpose: Байты блоков, живых после последней сборки.
    modifies: -
    example: Live() = 0 до первой сборки
*)
procedure Live*(): longint;
  var result: longint;
begin
  result := live;
  return result
end Live;

(*@ purpose: Число сборок.
    modifies: -
    example: Count() = 0 до первой сборки
*)
procedure Count*(): longint;
  var result: longint;
begin
  result := count;
  return result
end Count;

(*@ purpose: Байты кучи от её начала до top.
    modifies: -
    example: Used() = 0 до первого выделения
*)
procedure Used*(): longint;
  var result: longint;
begin
  result := top - lo;
  return result
end Used;

end KGc.
