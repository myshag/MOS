(*@ module: KIommu
    kind: system
    purpose: IOMMU Intel VT-d (docs/KERNEL.md, раздел 19): устройство процесса-драйвера
      видит в DMA только буферы своего драйвера. У каждого процесса с устройствами -- свой
      домен (таблицы переводов второго уровня, адрес устройства = физический адрес); устройство
      входит в домен своего процесса (Attach), буфер драйвера отображается в домен (Map,
      системный вызов Grant). Устройства, не отданные процессам, -- в сквозном режиме (ядро
      им доверяет), устройства кончившихся драйверов не видят ничего (Detach).
    note: Регистры ищутся в таблице ACPI DMAR (первый DRHD) и читаются через окно устройств
      KVm (3--4 ГиБ без кэша); IOMMU вне окна -- его как будто нет. Таблицы: корневая (запись
      на шину, шины 0..Buses - 1) -> таблица контекстов шины (запись на устройство-функцию:
      адрес таблиц домена, вид перевода, ширина AW, номер домена) -> таблицы домена (Levels
      уровня по 512 записей: 3 при ширине 39 битов, 4 при 48; запись -- адрес, биты чтения и
      записи). Номер домена процесса p -- p + 2, домен 1 -- сквозной (вид перевода 10b, если
      ECAP.PT). Включается при первом Attach: корневая таблица (SRTP), сброс кэшей
      контекстов и переводов (глобально), перевод (TE). После каждой смены записей кэши
      сбрасываются глобально. QEMU читает таблицы из памяти сам, поэтому сброс строк кэша
      процессора (ECAP.C = 0) не нужен; на железе -- нужен (позже). Прерывания не
      переназначаются (intremap -- позже).
*)
module KIommu;

import KAcpi, KFrame, KPci, KProc, Machine;

const
  Dmar = 52414D44H;          (* подпись таблицы "DMAR" *)
  Gate = 0C0000000H; Roof = 100000000H;   (* окно устройств KVm: 3--4 ГиБ *)
  Cap = 8; Ecap = 10H; Gcmd = 18H; Gsts = 1CH; Rtaddr = 20H; Ccmd = 28H;   (* регистры *)
  Te = 80000000H; Srtp = 40000000H;   (* биты GCMD и GSTS: перевод, корневая таблица *)
  Buses = 4;                 (* шины, как у KPci *)
  Page = 4096;
  Mask = 1000000000000H;     (* адрес в записи -- биты 12..51 *)
  Rw = 3;                    (* биты записи таблицы домена: чтение, запись *)
  Pass = 1;                  (* домен сквозного режима *)
  Procs = KProc.Max;
  Spin = 1000000;            (* попыток дождаться регистра *)

var
  tried, found, on, pass: boolean;   (* поиск был; IOMMU есть; перевод включён; есть PT *)
  base, iotlb: longint;      (* регистры; регистр сброса переводов *)
  levels, width: integer;    (* уровней таблиц домена; поле AW контекста *)
  root: longint;             (* корневая таблица *)
  context: array Buses of longint;   (* таблицы контекстов шин *)
  top: array Procs of longint;       (* таблица верхнего уровня домена процесса (0 -- нет) *)
  users: array Procs of integer;     (* устройств в домене *)

(*@ purpose: Найти IOMMU: таблица DMAR, первый DRHD (адрес регистров), ширина таблиц
      (CAP.SAGAW), сквозной режим (ECAP.PT), регистр сброса переводов (ECAP.IRO).
    modifies: tried, found, base, iotlb, levels, width, pass
*)
procedure Init;
  var t, s, sagaw, ecap: longint;
begin
  tried := true; found := false; t := KAcpi.Table(Dmar); base := 0;
  if t # 0 then
    s := t + 48;
    (*@ invariant -: структуры до s просмотрены
        variant: t + Machine.Get32(t + 4) - s
    *)
    while (s + 16 <= t + Machine.Get32(t + 4)) & (Machine.Get16(s + 2) >= 4) do
      if (base = 0) & (Machine.Get16(s) = 0) then base := Machine.Get64(s + 8) end;
      s := s + Machine.Get16(s + 2)
    end
  end;
  found := (base >= Gate) & (base + Page <= Roof) & (base mod Page = 0);
  if found then
    sagaw := Machine.Get64(base + Cap) div 100H mod 20H;
    if sagaw div 2 mod 2 = 1 then levels := 3; width := 1
    elsif sagaw div 4 mod 2 = 1 then levels := 4; width := 2
    else found := false
    end;
    ecap := Machine.Get64(base + Ecap);
    pass := ecap div 40H mod 2 = 1;
    iotlb := base + ecap div 100H mod 400H * 16 + 8
  end
end Init;

(*@ purpose: IOMMU есть (при первом вызове -- найти его).
    modifies: tried, found, base, iotlb, levels, width, pass
    example: Present() -- истина у QEMU -machine q35 -device intel-iommu
*)
procedure Present*(): boolean;
  var result: boolean;
begin
  if ~tried then Init end;
  result := found;
  return result
end Present;

(*@ purpose: Команда bit в GCMD (перевод остаётся, если включён); ждать её бита в GSTS.
    pre 20: found
    modifies: io
    example: Command(Srtp)
*)
procedure Command(bit: longint);
  var v: longint; n: integer;
begin
  assert(found, 20);
  v := bit;
  if (bit # Te) & on then v := v + Te end;
  Machine.Put32(base + Gcmd, v); n := 0;
  (*@ invariant -: бит ещё не встал
      variant: Spin - n
  *)
  while (Machine.Get32(base + Gsts) div bit mod 2 = 0) & (n < Spin) do inc(n) end
end Command;

(*@ purpose: Сбросить кэши IOMMU глобально: контексты (CCMD) и переводы (IOTLB).
    pre 20: found
    modifies: io
    example: Flush после смены записи контекста
*)
procedure Flush;
  var n: integer;
begin
  assert(found, 20);
  Machine.Put64(base + Ccmd, min(longint) + 2000000000000000H); n := 0;
  (*@ invariant -: сброс контекстов идёт
      variant: Spin - n
  *)
  while (Machine.Get64(base + Ccmd) < 0) & (n < Spin) do inc(n) end;
  Machine.Put64(iotlb, min(longint) + 1000000000000000H); n := 0;
  (*@ invariant -: сброс переводов идёт
      variant: Spin - n
  *)
  while (Machine.Get64(iotlb) < 0) & (n < Spin) do inc(n) end
end Flush;

(*@ purpose: Адрес записи контекста устройства dev (адрес конфигурации KPci); 0 -- шина вне
      Buses.
    pre 20: root # 0
    modifies: -
    example: Entry(KPci.Dev(0, 4, 0)) = context[0] + 16 * 20H
*)
procedure Entry(dev: longint): longint;
  var result, bus: longint;
begin
  assert(root # 0, 20);
  bus := dev div 10000H mod 100H; result := 0;
  if bus < Buses then result := context[bus] + 16 * (dev div 100H mod 100H) end;
  return result
end Entry;

(*@ purpose: Включить перевод: корневая таблица и таблицы контекстов, устройства шин -- в
      сквозном режиме (если он есть, иначе их DMA закрыт), SRTP, сброс кэшей, TE.
    pre 20: found & ~on
    modifies: root, context, on, память страниц, io
    example: Start при первом Attach
*)
procedure Start;
  var b, s: integer; e: longint;
begin
  assert(found & ~on, 20);
  root := KFrame.Alloc();
  for b := 0 to Buses - 1 do
    context[b] := KFrame.Alloc(); Machine.Put64(root + 16 * b, context[b] + 1);
    for s := 0 to 31 do
      if pass & (KPci.Read(KPci.Dev(b, s, 0), 0) mod 10000H # 0FFFFH) then
        e := Entry(KPci.Dev(b, s, 0));
        Machine.Put64(e + 8, width + Pass * 100H); Machine.Put64(e, 8 + 1)
      end
    end
  end;
  Machine.Put64(base + Rtaddr, root);
  Command(Srtp); Flush; Command(Te); on := true
end Start;

(*@ purpose: Устройство dev (адрес конфигурации) входит в домен процесса p: его DMA видит
      только то, что отображено в домене (Map).
    pre 20: Present() & (p >= 0) & (p < Procs)
    modifies: root, context, on, top, users, память страниц, io
    example: Attach(dev, p) в KDev.Take
*)
procedure Attach*(dev: longint; p: integer);
  var e: longint;
begin
  assert(Present() & (p >= 0) & (p < Procs), 20);
  if ~on then Start end;
  e := Entry(dev);
  if e # 0 then
    if top[p] = 0 then top[p] := KFrame.Alloc() end;
    Machine.Put64(e, 0); Machine.Put64(e + 8, width + (p + 2) * 100H);
    Machine.Put64(e, top[p] + 1); inc(users[p]); Flush
  end
end Attach;

(*@ purpose: Освободить таблицу t домена уровня level и таблицы под ней (страницы буферов
      остаются).
    pre 20: (t > 0) & (t mod Page = 0) & (level >= 1)
    modifies: память страниц
    example: Release(top[p], levels)
*)
procedure Release(t: longint; level: integer);
  var i: integer; e: longint;
begin
  assert((t > 0) & (t mod Page = 0) & (level >= 1), 20);
  if level > 1 then
    for i := 0 to 511 do
      e := Machine.Get64(t + 8 * i);
      if e mod 2 = 1 then Release(e mod Mask div Page * Page, level - 1) end
    end
  end;
  KFrame.Free(t)
end Release;

(*@ purpose: Устройство dev выходит из домена процесса p: его DMA закрыт совсем; домен без
      устройств освобождается.
    pre 20: Present() & (p >= 0) & (p < Procs)
    modifies: top, users, память страниц, io
    example: Detach(dev, p) -- драйвер кончился
*)
procedure Detach*(dev: longint; p: integer);
  var e: longint;
begin
  assert(Present() & (p >= 0) & (p < Procs), 20);
  if on then
    e := Entry(dev);
    if e # 0 then
      Machine.Put64(e, 0); Machine.Put64(e + 8, 0); Flush;
      if users[p] > 0 then dec(users[p]) end;
      if (users[p] = 0) & (top[p] # 0) then Release(top[p], levels); top[p] := 0 end
    end
  end
end Detach;

(*@ purpose: Запись последнего уровня для адреса va в домене p (недостающие таблицы
      создаются).
    pre 20: (p >= 0) & (p < Procs) & (top[p] # 0) & (va >= 0)
    modifies: память страниц
    example: Machine.Put64(Leaf(p, va), va + Rw)
*)
procedure Leaf(p: integer; va: longint): longint;
  var result, t, e, span: longint; l, i: integer;
begin
  assert((p >= 0) & (p < Procs) & (top[p] # 0) & (va >= 0), 20);
  t := top[p];
  for l := levels to 2 by -1 do
    span := Page;
    for i := 1 to l - 1 do span := span * 512 end;
    e := Machine.Get64(t + 8 * (va div span mod 512));
    if e mod 2 = 0 then
      e := KFrame.Alloc() + Rw; Machine.Put64(t + 8 * (va div span mod 512), e)
    end;
    t := e mod Mask div Page * Page
  end;
  result := t + 8 * (va div Page mod 512);
  return result
end Leaf;

(*@ purpose: Отобразить в домен процесса p страницы [a, a + n) сами на себя (буфер DMA его
      драйвера); у процесса без домена -- ничего.
    pre 20: Present() & (p >= 0) & (p < Procs)
    pre 21: (a > 0) & (a mod Page = 0) & (n >= 0) & (n mod Page = 0)
    modifies: память страниц, io
    example: Map(p, буфер, 8192) -- системный вызов Grant
*)
procedure Map*(p: integer; a, n: longint);
  var va: longint;
begin
  assert(Present() & (p >= 0) & (p < Procs), 20);
  assert((a > 0) & (a mod Page = 0) & (n >= 0) & (n mod Page = 0), 21);
  if on & (top[p] # 0) then
    va := a;
    (*@ invariant -: страницы [a, va) отображены
        variant: a + n - va
    *)
    while va < a + n do Machine.Put64(Leaf(p, va), va + Rw); va := va + Page end;
    Flush
  end
end Map;

end KIommu.
