(*@ module: KCall
    kind: system
    purpose: Системные вызовы хранилища и устройств (docs/KERNEL.md, разделы 16 и 18; их
      номера разбирает KSys): Save (9) и Load (10) -- состояние сервиса на диске под ключом a
      длины b, данные -- c, длина (наибольшая длина) -- d (KStore: результат Save -- 0, Load --
      длина данных); Device (11) -- сведение a об устройстве номер b процесса (0 -- первый
      порт, 1 -- число портов, 2 -- линия прерывания, 3 -- число устройств процесса), Pending
      (12) -- прерываний устройства номер a с прошлого вопроса, Unmask (13) -- устройству a
      снова можно просить прерывания (KDev); в Device c -- смещение слова конфигурации или
      номер BAR (KDev.Info). Grant (14) -- буфер DMA процесса с адресом a (блок обменной кучи
      вида KXMem.Buffer, его владелец -- процесс) виден его устройствам: целые страницы
      блока отображаются в домен процесса в IOMMU (KIommu.Map); без IOMMU -- ничего (0).
      Неверный вызов -- результат -1.
    note: Ключ Save и Load -- внутри пространства процесса (KUser.Span), данные -- там же или
      в блоке обменной кучи, которым владеет процесс (Held: в нём сервер собирает запись,
      KSvc.Keep); на время Save и Load прерывания разрешены (диск будит hlt). Диск, отданный
      процессу-драйверу (KDev), хранилище не трогает: Save и Load тогда -- -1.
*)
module KCall;

import KBlk, KDev, KIommu, KStore, KUser, KXMem, Machine;

const
  Save* = 9; Load* = 10; Device* = 11; Pending* = 12; Unmask* = 13; Grant* = 14;   (* вызовы *)
  Page = 4096;
  Bad = -1;                          (* результат: вызов неверен *)

(*@ purpose: n байтов с адреса a -- в данных блока обменной кучи, которым владеет процесс p
      (в таком блоке сервер собирает запись Save и Load, KSvc.Keep): чужие блоки и заголовки
      ядро по просьбе процесса не пишет и не читает. Блок ищется обходом области, как у Expose.
    pre 20: p >= 0
    modifies: -
    example: Held(p, KXMem.New(80, KXMem.Name, p + 2), 80)
*)
procedure Held(p: integer; a, n: longint): boolean;
  var result: boolean; b: longint;
begin
  assert(p >= 0, 20);
  b := KXMem.First();
  (*@ invariant -: блоки до b -- не a
      variant: -
  *)
  while (b # 0) & (b # a) do b := KXMem.Next(b) end;
  result := (b # 0) & (n >= 0) & (KXMem.Kind(b) # KXMem.Free) & (KXMem.Owner(b) = p + 2)
    & (n <= KXMem.Size(b));
  return result
end Held;

(*@ purpose: Save (save) или Load (~save) хранилища KStore процессом p: ключ -- b байтов с
      адреса a, данные -- с адреса c (в пространстве процесса или в его блоке обменной кучи),
      их длина (наибольшая -- для Load) -- d; результат -- 0 или длина данных Load, Bad --
      адреса неверны, диск у драйвера или не вышло.
    pre 20: p >= 0
    modifies: память процесса, io, диск
    example: Keep(p, true, адрес "/svc/Store", 10, адрес, 64) = 0
*)
procedure Keep(p: integer; save: boolean; a, b, c, d: longint): longint;
  var result: longint;
begin
  assert(p >= 0, 20);
  result := Bad;
  if (b > 0) & (b <= KStore.Key) & (d >= 0) & (d <= KStore.Max) & KUser.Span(a, b)
      & (KUser.Span(c, d) or Held(p, c, d)) & ~KDev.Owned(KBlk.Vendor, KBlk.Id) then
    Machine.Sti;
    if ~save then result := KStore.Load(a, short(b), c, d)
    elsif KStore.Save(a, short(b), c, d) then result := 0
    end;
    Machine.Cli
  end;
  return result
end Keep;

(*@ purpose: Блок a обменной кучи -- буфер DMA процесса p: отобразить его целые страницы в
      домен процесса в IOMMU; результат -- 0, Bad -- a не такой блок.
    pre 20: p >= 0
    modifies: таблицы IOMMU, io
    example: Expose(p, буфер) = 0
*)
procedure Expose(p: integer; a: longint): longint;
  var result, b, lo, hi: longint;
begin
  assert(p >= 0, 20);
  result := Bad; b := KXMem.First();
  (*@ invariant -: блоки до b -- не a
      variant: -
  *)
  while (b # 0) & (b # a) do b := KXMem.Next(b) end;
  if (b # 0) & (KXMem.Kind(b) = KXMem.Buffer) & (KXMem.Owner(b) = p + 2) then
    result := 0; lo := (a + Page - 1) div Page * Page; hi := (a + KXMem.Size(a)) div Page * Page;
    if KIommu.Present() & (lo < hi) then KIommu.Map(p, lo, hi - lo) end
  end;
  return result
end Expose;

(*@ purpose: Системный вызов n (Save .. Grant) с аргументами a, b, c, d процесса p.
    pre 20: (p >= 0) & (n >= Save) & (n <= Grant)
    modifies: память процесса, устройства, io, диск
    example: Call(p, Pending, 0, 0, 0, 0) = 1
*)
procedure Call*(p: integer; n, a, b, c, d: longint): longint;
  var result: longint;
begin
  assert((p >= 0) & (n >= Save) & (n <= Grant), 20);
  result := Bad;
  if (n = Save) or (n = Load) then result := Keep(p, n = Save, a, b, c, d)
  elsif n = Device then result := KDev.Info(p, b, a, c)
  elsif n = Grant then result := Expose(p, a)
  elsif n = Pending then result := KDev.Pending(p, a)
  elsif KDev.Unmask(p, a) then result := 0
  end;
  return result
end Call;

(*@ purpose: Тик таймера прервал кольцо 3: сказать драйверам о прерываниях, пришедших в ядре.
    modifies: устройства, процессы, очередь готовых KTask
    example: Poll в обработчике тика KSys
*)
procedure Poll*;
  var n: integer;
begin
  n := KDev.Deliver()
end Poll;

end KCall.
