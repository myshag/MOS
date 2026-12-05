(*@ module: KVm
    kind: system
    purpose: Адресные пространства процессов (docs/KERNEL.md, раздел 11): таблицы страниц
      x86-64, в которых первый 1 ГиБ -- ядро (общий каталог boot.asm, только кольцо 0), а
      второй [Low, High) -- память процесса страницами по 4 КиБ (кольцо 3).
    note: Пространство -- адрес таблицы PML4 (значение CR3). PML4[0] -> своя PDPT: PDPT[0] --
      общий каталог ядра (запись kernel из New), PDPT[1] -- каталог процесса, его записи --
      таблицы страниц. Таблицы и страницы -- от KFrame. Обменная куча (KMem.Exchange) лежит в
      памяти ядра, и процессы видят её по тем же адресам: в общем каталоге ядра её большие
      страницы помечены битом User (Share), остальные -- только для кольца 0. PDPT[3] -- окно
      устройств: 3--4 ГиБ сами на себя, большими страницами без кэша, только для кольца 0
      (Window: регистры IOMMU, docs/KERNEL.md, раздел 19); его запись копируется в каждое новое
      пространство. Страница устройства в процессе (Device: регистры BAR драйвера) -- без
      кэша и с битом Foreign: её не даёт KFrame, и Free её не освобождает. Привилегированных
      команд модуль не выполняет (CR3 грузит KTask), поэтому его проверяют и на Linux
      (VmTest; kernel = 0).
*)
module KVm;

import KFrame, KMem, Machine;

const
  Low* = 40000000H;     (* начало памяти процесса: 1 ГиБ *)
  High* = 80000000H;    (* конец: 2 ГиБ *)
  Page = KFrame.Size;
  Present = 1; Write = 2; User = 4;   (* биты записи таблицы *)
  Table = Present + Write + User;     (* запись, ведущая к следующей таблице *)
  AdrMask = 1000000000000H;           (* адрес в записи -- биты 12..51 *)
  Large = 200000H;                    (* большая страница каталога ядра *)
  Pwt = 8; Pcd = 10H; Big = 80H;      (* биты записи: без кэша (оба), большая страница *)
  Foreign = 200H;                     (* бит 9 (для программы): страница устройства *)
  Gate = 0C0000000H;                  (* начало окна устройств: 3 ГиБ *)

var
  window: longint;                    (* запись PDPT[3]: каталог окна устройств (0 -- нет) *)

(*@ purpose: Адрес таблицы или страницы в записи e (0 -- записи нет).
    modifies: -
    example: Target(201003H) = 201000H
*)
procedure Target(e: longint): longint;
  var result: longint;
begin
  result := 0;
  if e mod 2 = Present then result := e mod AdrMask div Page * Page end;
  return result
end Target;

(*@ purpose: Открыть процессам обменную кучу в каталоге ядра kernel: её большим страницам --
      бит User.
    pre 20: kernel # 0
    modifies: каталог ядра
    example: Share(kernel) в New
*)
procedure Share(kernel: longint);
  var pd, va, lo, hi, e: longint;
begin
  assert(kernel # 0, 20);
  KMem.Exchange(lo, hi); pd := Target(kernel); va := lo;
  (*@ invariant -: большие страницы [lo, va) открыты
      variant: hi - va
  *)
  while va < hi do
    e := Machine.Get64(pd + 8 * (va div Large));
    if e div User mod 2 = 0 then Machine.Put64(pd + 8 * (va div Large), e + User) end;
    va := va + Large
  end
end Share;

(*@ purpose: Новое пустое пространство; kernel -- запись PDPT[0] (каталог ядра; 0 -- без
      ядра, на Linux). Обменная куча в нём открыта кольцу 3.
    post 60: (result > 0) & (result mod Page = 0)
    modifies: память страниц, каталог ядра
    example: cr3 := New(Kernel())
*)
procedure New*(kernel: longint): longint;
  var result, pdpt, k: longint;
begin
  result := KFrame.Alloc(); pdpt := KFrame.Alloc(); k := kernel;
  if k # 0 then
    Share(k);
    if k div User mod 2 = 0 then k := k + User end
  end;
  Machine.Put64(result, pdpt + Table); Machine.Put64(pdpt, k);
  if window # 0 then Machine.Put64(pdpt + 24, window) end;
  assert((result > 0) & (result mod Page = 0), 60);
  return result
end New;

(*@ purpose: Окно устройств в пространстве cr3 (ядра): PDPT[3] -- каталог, отображающий
      3--4 ГиБ сами на себя большими страницами без кэша, только для кольца 0; пространства,
      созданные потом (New), получают его же.
    pre 20: (cr3 > 0) & (cr3 mod Page = 0)
    modifies: window, память страниц
    example: Window(Machine.ReadCR(3)) до первого процесса
*)
procedure Window*(cr3: longint);
  var pd: longint; i: integer;
begin
  assert((cr3 > 0) & (cr3 mod Page = 0), 20);
  if window = 0 then
    pd := KFrame.Alloc();
    for i := 0 to 511 do
      Machine.Put64(pd + 8 * i, Gate + i * Large + Present + Write + Big + Pwt + Pcd)
    end;
    window := pd + Present + Write;
    Machine.Put64(Target(Machine.Get64(cr3)) + 24, window)
  end
end Window;

(*@ purpose: Запись PDPT[0] пространства cr3 (каталог ядра) -- для New в других пространствах.
    pre 20: (cr3 > 0) & (cr3 mod Page = 0)
    modifies: -
    example: kernel := Kernel(Machine.ReadCR(3))
*)
procedure Kernel*(cr3: longint): longint;
  var result: longint;
begin
  assert((cr3 > 0) & (cr3 mod Page = 0), 20);
  result := Machine.Get64(Target(Machine.Get64(cr3)));
  return result
end Kernel;

(*@ purpose: Адрес записи таблицы страниц для адреса va пространства sp; make -- создать
      недостающие каталог и таблицу (иначе 0, если их нет).
    pre 20: (sp > 0) & (va >= Low) & (va < High)
    modifies: память страниц
    example: Slot(sp, Low, true)
*)
procedure Slot(sp, va: longint; make: boolean): longint;
  var result, pdpt, pd, pt: longint;
begin
  assert((sp > 0) & (va >= Low) & (va < High), 20);
  result := 0;
  pdpt := Target(Machine.Get64(sp)); pd := Target(Machine.Get64(pdpt + 8));
  if (pd = 0) & make then pd := KFrame.Alloc(); Machine.Put64(pdpt + 8, pd + Table) end;
  if pd # 0 then
    pd := pd + 8 * ((va - Low) div 200000H);
    pt := Target(Machine.Get64(pd));
    if (pt = 0) & make then pt := KFrame.Alloc(); Machine.Put64(pd, pt + Table) end;
    if pt # 0 then result := pt + 8 * (va div Page mod 512) end
  end;
  return result
end Slot;

(*@ purpose: Адрес в ядре байта va пространства sp (0 -- страница не отображена).
    pre 20: (sp > 0) & (va >= Low) & (va < High)
    modifies: -
    example: Lookup(sp, Low + 5) = Map(sp, Low, true) + 5
*)
procedure Lookup*(sp, va: longint): longint;
  var result, s: longint;
begin
  assert((sp > 0) & (va >= Low) & (va < High), 20);
  result := 0; s := Slot(sp, va, false);
  if s # 0 then
    result := Target(Machine.Get64(s));
    if result # 0 then result := result + va mod Page end
  end;
  return result
end Lookup;

(*@ purpose: Отобразить страницу va пространства sp на новую обнулённую страницу (write --
      для записи); результат -- её адрес в ядре.
    pre 20: (sp > 0) & (va >= Low) & (va < High) & (va mod Page = 0)
    pre 21: Lookup(sp, va) = 0
    post 60: (result > 0) & (Lookup(sp, va) = result)
    modifies: память страниц
    example: Map(sp, Low, true)
*)
procedure Map*(sp, va: longint; write: boolean): longint;
  var result, e: longint;
begin
  assert((sp > 0) & (va >= Low) & (va < High) & (va mod Page = 0), 20);
  assert(Lookup(sp, va) = 0, 21);
  result := KFrame.Alloc(); e := result + Present + User;
  if write then e := e + Write end;
  Machine.Put64(Slot(sp, va, true), e);
  assert((result > 0) & (Lookup(sp, va) = result), 60);
  return result
end Map;

(*@ purpose: Отобразить страницу va пространства sp на страницу устройства pa (регистры
      BAR) -- для кольца 3, для записи, без кэша; Free её не освобождает.
    pre 20: (sp > 0) & (va >= Low) & (va < High) & (va mod Page = 0)
    pre 21: (pa > 0) & (pa mod Page = 0) & (pa < AdrMask) & (Lookup(sp, va) = 0)
    modifies: память страниц
    example: Device(sp, 78000000H, 0FEBF0000H)
*)
procedure Device*(sp, va, pa: longint);
begin
  assert((sp > 0) & (va >= Low) & (va < High) & (va mod Page = 0), 20);
  assert((pa > 0) & (pa mod Page = 0) & (pa < AdrMask) & (Lookup(sp, va) = 0), 21);
  Machine.Put64(Slot(sp, va, true), pa + Present + Write + User + Pwt + Pcd + Foreign)
end Device;

(*@ purpose: Освободить таблицу страниц pt и страницы, на которые она ведёт (кроме страниц
      устройств).
    pre 20: (pt > 0) & (pt mod Page = 0)
    modifies: память страниц
    example: Release(pt) в Free
*)
procedure Release(pt: longint);
  var f, e: longint; j: integer;
begin
  assert((pt > 0) & (pt mod Page = 0), 20);
  for j := 0 to 511 do
    e := Machine.Get64(pt + 8 * j); f := Target(e);
    if (f # 0) & (e div Foreign mod 2 = 0) then KFrame.Free(f) end
  end;
  KFrame.Free(pt)
end Release;

(*@ purpose: Освободить пространство sp: страницы процесса, его таблицы, каталог, PDPT и
      PML4 (каталог ядра остаётся). Пространство не должно быть загружено в CR3.
    pre 20: (sp > 0) & (sp mod Page = 0)
    modifies: память страниц
    example: Free(sp) после конца процесса
*)
procedure Free*(sp: longint);
  var pdpt, pd, pt: longint; i: integer;
begin
  assert((sp > 0) & (sp mod Page = 0), 20);
  pdpt := Target(Machine.Get64(sp)); pd := Target(Machine.Get64(pdpt + 8));
  if pd # 0 then
    for i := 0 to 511 do
      pt := Target(Machine.Get64(pd + 8 * i));
      if pt # 0 then Release(pt) end
    end;
    KFrame.Free(pd)
  end;
  KFrame.Free(pdpt); KFrame.Free(sp)
end Free;

end KVm.
