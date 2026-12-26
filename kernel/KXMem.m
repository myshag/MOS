(*@ module: KXMem
    kind: system
    purpose: Общая область обменной кучи (PROCESSES.md, раздел 3; docs/KERNEL.md, раздел 12):
      блоки объектов, каналов, имён и раскладок, у каждого -- вид и владелец. Область одна на
      машину и лежит по одному адресу в ядре и во всех процессах (KMem.Exchange), поэтому
      указатель обменной кучи значит одно и то же везде, и сообщение переходит из процесса в
      процесс без копирования.
    note: В начале области -- заголовок Start байт: Magic, конец области, граница выданного,
      общие слова (Slot: число живых объектов, список имён, список раскладок) и свободные
      списки по классам. Блок -- заголовок 16 байт [класс +0, вид +1, владелец (i32) +4,
      размер блока +8] и данные; размер блока -- степень двойки, не меньше Least. Блоки идут
      подряд от Start, поэтому область обходится по заголовкам (First, Next) -- так ядро
      находит блоки кончившегося процесса (K-4). Освобождённый блок -- в списке своего класса
      (ссылка -- в первом слове данных), заголовок остаётся. Заголовок области пишет тот, кто
      обратился к ней первым (ядро или процесс). Кода владельца KXMem не толкует: это делает
      KXHeap.
*)
module KXMem;

import KMem, Machine;

const
  Magic = 58534F4DH;         (* "MOSX" -- первое слово области *)
  Start = 1000H;             (* заголовок области *)
  Head* = 16;                (* заголовок блока *)
  Least = 64;                (* наименьший блок *)
  Classes = 48;              (* свободных списков *)
  Lists = 64;                (* свободный список класса c -- слово Lists + 8 * c *)
  Live* = 24; Names* = 32; Layouts* = 40;   (* общие слова заголовка (Slot) *)
  Free* = 0; Object* = 1; Channel* = 2; Name* = 3; Layout* = 4;   (* виды блоков *)
  Buffer* = 5;               (* буфер драйвера для DMA (docs/KERNEL.md, раздел 18) *)
  NoMemory = 7;              (* вид ловушки okc_trap: out of memory *)

var
  base, limit: longint;      (* область [base, limit) *)

(*@ purpose: Получить область у KMem при первом обращении; заголовок области написать, если
      его ещё нет.
    post 60: base > 0
    modifies: base, limit, заголовок области
    example: Ready в начале New
*)
procedure Ready;
begin
  if base = 0 then
    KMem.Exchange(base, limit);
    if Machine.Get64(base) # Magic then
      Machine.Fill(base, Start, 0); Machine.Put64(base, Magic);
      Machine.Put64(base + 8, limit); Machine.Put64(base + 16, base + Start)
    end
  end;
  assert(base > 0, 60)
end Ready;

(*@ purpose: Область обменной кучи [lo, hi) (для ядра: её отображают в процессы).
    post 60: lo < hi
    modifies: base, limit, заголовок области, lo, hi
    example: Region(lo, hi) -- hi - lo кратно 2 МиБ
*)
procedure Region*(var lo, hi: longint);
begin
  Ready; lo := base; hi := limit;
  assert(lo < hi, 60)
end Region;

(*@ purpose: Адрес общего слова k заголовка области (Live, Names, Layouts).
    pre 20: (k = Live) or (k = Names) or (k = Layouts)
    modifies: base, limit, заголовок области
    example: Machine.Get64(Slot(Names)) -- первое имя
*)
procedure Slot*(k: integer): longint;
  var result: longint;
begin
  assert((k = Live) or (k = Names) or (k = Layouts), 20);
  Ready; result := base + k;
  return result
end Slot;

(*@ purpose: Новый блок для n байт данных вида kind с владельцем owner; результат -- адрес
      обнулённых данных. Места нет -- ловушка out of memory.
    pre 20: (n >= 0) & (kind > Free) & (owner >= 0)
    post 60: (result > base) & (result mod 16 = 0)
    modifies: base, limit, заголовок области, память области, io
    example: p := New(24, Object, 2)
*)
procedure New*(n: longint; kind, owner: integer): longint;
  var result, bytes, b, list: longint; c: integer;
begin
  assert((n >= 0) & (kind > Free) & (owner >= 0), 20);
  Ready;
  if n > limit - base then Machine.Trap(NoMemory, 0, 0, 0) end;
  bytes := Least; c := 6;
  (*@ invariant -: блоки меньше bytes малы для n байт данных
      variant: n + Head - bytes
  *)
  while bytes < n + Head do bytes := 2 * bytes; inc(c) end;
  list := base + Lists + 8 * c;
  if Machine.Get64(list) # 0 then
    result := Machine.Get64(list); Machine.Put64(list, Machine.Get64(result))
  else
    b := Machine.Get64(base + 16);
    if b + bytes > limit then Machine.Trap(NoMemory, 0, 0, 0) end;
    Machine.Put64(base + 16, b + bytes); result := b + Head;
    Machine.Put8(b, c); Machine.Put64(b + 8, bytes)
  end;
  Machine.Fill(result, bytes - Head, 0);
  Machine.Put8(result - Head + 1, kind); Machine.Put32(result - Head + 4, owner);
  assert((result > base) & (result mod 16 = 0), 60);
  return result
end New;

(*@ purpose: Вид блока с данными p (Free -- свободен).
    pre 20: p > base
    modifies: -
    example: Kind(p) = Object
*)
procedure Kind*(p: longint): integer;
  var result: integer;
begin
  assert(p > base, 20);
  result := short(Machine.Get8(p - Head + 1));
  return result
end Kind;

(*@ purpose: Байтов данных блока с данными p (размер блока без заголовка).
    pre 20: p > base
    post 60: result > 0
    modifies: -
    example: Size(New(100, Object, 2)) = 112
*)
procedure Size*(p: longint): longint;
  var result: longint;
begin
  assert(p > base, 20);
  result := Machine.Get64(p - Head + 8) - Head;
  assert(result > 0, 60);
  return result
end Size;

(*@ purpose: Владелец блока с данными p.
    pre 20: p > base
    modifies: -
    example: Owner(New(8, Object, 3)) = 3
*)
procedure Owner*(p: longint): integer;
  var result: integer;
begin
  assert(p > base, 20);
  result := short(Machine.Get32(p - Head + 4));
  return result
end Owner;

(*@ purpose: Блок с данными p получает владельца owner.
    pre 20: (p > base) & (owner >= 0) & (Kind(p) # Free)
    modifies: память области
    example: Give(p, Transit) -- сообщение в пути
*)
procedure Give*(p: longint; owner: integer);
begin
  assert((p > base) & (owner >= 0) & (Kind(p) # Free), 20);
  Machine.Put32(p - Head + 4, owner)
end Give;

(*@ purpose: Вернуть блок с данными p в свободный список его класса.
    pre 20: (p > base) & (Kind(p) # Free)
    modifies: заголовок области, память области
    example: Release(p) -- dispose объекта
*)
procedure Release*(p: longint);
  var list: longint;
begin
  assert((p > base) & (Kind(p) # Free), 20);
  list := base + Lists + 8 * Machine.Get8(p - Head);
  Machine.Put8(p - Head + 1, Free); Machine.Put32(p - Head + 4, 0);
  Machine.Put64(p, Machine.Get64(list)); Machine.Put64(list, p)
end Release;

(*@ purpose: Данные первого блока области (0 -- блоков нет); вместе с Next -- обход всех
      блоков, и свободных тоже.
    modifies: base, limit, заголовок области
    example: p := First(); while p # 0 do ...; p := Next(p) end
*)
procedure First*(): longint;
  var result: longint;
begin
  Ready; result := 0;
  if Machine.Get64(base + 16) > base + Start then result := base + Start + Head end;
  return result
end First;

(*@ purpose: Данные блока, который идёт за блоком p (0 -- p последний).
    pre 20: p > base
    modifies: -
    example: Next(First())
*)
procedure Next*(p: longint): longint;
  var result: longint;
begin
  assert(p > base, 20);
  result := p + Machine.Get64(p - Head + 8);
  if result - Head >= Machine.Get64(base + 16) then result := 0 end;
  return result
end Next;

end KXMem.
