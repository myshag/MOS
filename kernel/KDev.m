(*@ module: KDev
    kind: system
    purpose: Устройства процессов-драйверов (docs/KERNEL.md, разделы 18--20): драйвер --
      процесс кольца 3, ядро только отдаёт ему устройства. Слово пускача "pci:VVVV:DDDD"
      (Bind; слов может быть несколько -- устройства 0, 1, ... процесса) даёт устройство PCI:
      порты BAR0 (карта портов задачи, KUser.Open), окна памяти BAR (KUser.Device) и линию;
      с IOMMU (KIommu) устройство входит в домен процесса и видит в DMA только буферы,
      отданные вызовом Grant. Слово "isa:PPPP:NNNN:LLLL" (первый порт, число портов, линия,
      шестнадцатеричные; 0FFFFh -- линии нет) даёт устройство ISA: порты и линию (Legacy;
      клавиатура PS/2 -- "isa:0060:0005:0001"). Прерывание ядро не обслуживает: велит
      устройству молчать, считает его и будит процесс (KProc.Signal); процесс спрашивает
      Pending, снимает прерывание у устройства и разрешает просить снова (Unmask).
    note: Линию делят устройства PCI 2.3 (DisINTx, KPci.Quiet, Asks): обработчик велит
      молчать всем просящим, линия разрешена всегда. Устройство без DisINTx (и ISA) держит
      линию одно (alone): при прерывании запрещается вся линия. Обработчики -- у линий First
      .. 15 и у линии 1 для устройства ISA (обработчик KKbd заменяется); ложные 7 и 15 только
      подтверждаются. Разбудить процесс можно, только если прервано кольцо 3; иначе
      прерывание ждёт Deliver (тик таймера в кольце 3 -- KSys, простой ядра -- Pump, который
      ждёт в hlt, пока драйвер спит в ожидании устройства). Владелец кончился -- устройство
      останавливается (KPci.Stop), выходит из домена IOMMU и место освобождается: сразу, до
      уборки за процессом (Gone), и при обходе (Sweep). Обработчик сохраняет порт адреса
      конфигурации PCI (KPci.Mark, Back).
*)
module KDev;

import KIdle, KIommu, KPci, KPic, KProc, KUser, Machine;

const
  Slots = 64;           (* устройств процессов *)
  Lines = 16;           (* линий прерываний контроллера *)
  First = 3;            (* первая линия с обработчиком *)
  Kbd = 1;              (* линия клавиатуры: только для устройства ISA *)
  None = -1;
  Bars = 6;             (* BAR устройства *)
  Page = 4096;

var
  proc, rank: array Slots of integer;   (* процесс (None -- место свободно), номер у него *)
  base, ports, line: array Slots of integer;   (* порты, их число, линия (-1 -- нет) *)
  pci: array Slots of longint;          (* адрес конфигурации устройства *)
  window, span: array Slots * Bars of longint;   (* BAR i места d (d * Bars + i): адрес в
                                                    процессе и байтов (0 -- не память) *)
  mutes: array Slots of boolean;        (* устройство умеет молчать (DisINTx) *)
  pending: array Slots of longint;      (* прерываний, о которых процесс не спросил *)
  told: array Slots of boolean;         (* о них процессу уже сказали (KProc.Signal) *)
  users: array Lines of integer;        (* устройств на линии *)
  alone: array Lines of boolean;        (* линию держит устройство без DisINTx *)
  ready: boolean;                       (* таблицы начаты *)

(*@ purpose: Начать таблицы при первом обращении: устройств нет.
    modifies: proc, ready
    example: Init в начале Sweep
*)
procedure Init;
  var d: integer;
begin
  if ~ready then
    for d := 0 to Slots - 1 do proc[d] := None end;
    ready := true
  end
end Init;

(*@ purpose: Освободить место d: остановить устройство PCI (у устройства ISA -- только порты
      и линия), снять его с линии (последнее -- запретить линию).
    pre 20: (d >= 0) & (d < Slots) & (proc[d] # None)
    modifies: proc, users, alone, io
    example: Free(d) -- процесс устройства кончился
*)
procedure Free(d: integer);
  var l: integer;
begin
  assert((d >= 0) & (d < Slots) & (proc[d] # None), 20);
  l := line[d];
  if pci[d] # 0 then
    KPci.Stop(pci[d]);
    if KIommu.Present() then KIommu.Detach(pci[d], proc[d]) end
  end;
  if l >= 0 then
    dec(users[l]);
    if users[l] = 0 then KPic.Disable(l); alone[l] := false end
  end;
  proc[d] := None
end Free;

(*@ purpose: Освободить устройства кончившихся процессов.
    modifies: proc, ready, users, alone, io
    example: Sweep в Slot и Deliver
*)
procedure Sweep;
  var d: integer;
begin
  Init;
  for d := 0 to Slots - 1 do
    if proc[d] # None then
      if ~KProc.Alive(proc[d]) then Free(d) end
    end
  end
end Sweep;

(*@ purpose: Устройство номер k живого процесса p (None -- нет).
    modifies: proc, ready, users, alone, io
    example: Slot(KUser.Current(), 0)
*)
procedure Slot(p: integer; k: longint): integer;
  var result, d: integer;
begin
  Sweep; result := None;
  for d := 0 to Slots - 1 do
    if (proc[d] = p) & (p # None) & (rank[d] = k) then result := d end
  end;
  return result
end Slot;

(*@ purpose: Устройств у процесса p.
    post 60: result >= 0
    modifies: proc, ready, users, alone, io
    example: Count(p) = 2 -- два слова "pci:..." у процесса
*)
procedure Count(p: integer): integer;
  var result, d: integer;
begin
  Sweep; result := 0;
  for d := 0 to Slots - 1 do
    if (proc[d] = p) & (p # None) then inc(result) end
  end;
  assert(result >= 0, 60);
  return result
end Count;

(*@ purpose: Сказать владельцам устройств о новых прерываниях (KProc.Signal); результат --
      скольким сказано. Зовётся, когда очередь задач ядра согласована: из кольца 3 или из
      простоя.
    post 60: result >= 0
    modifies: told, proc, users, alone, процессы, очередь готовых KTask, io
    example: n := Deliver() в Pump
*)
procedure Deliver*(): integer;
  var result, d: integer;
begin
  Sweep; result := 0;
  for d := 0 to Slots - 1 do
    if (proc[d] # None) & (pending[d] > 0) & ~told[d] then
      told[d] := true; KProc.Signal(proc[d]); inc(result)
    end
  end;
  assert(result >= 0, 60);
  return result
end Deliver;

(*@ purpose: Устройство d просит прерывания по линии l: велеть ему молчать (без DisINTx --
      запретить линию) и счесть прерывание; результат -- просило.
    pre 20: (d >= 0) & (d < Slots) & (l >= 0) & (l < Lines)
    modifies: pending, told, io
    example: if Claim(d, 11) then ... end
*)
procedure Claim(d, l: integer): boolean;
  var result: boolean;
begin
  assert((d >= 0) & (d < Slots) & (l >= 0) & (l < Lines), 20);
  result := false;
  if (proc[d] # None) & (line[d] = l) then
    if ~mutes[d] then KPic.Disable(l); result := true
    elsif KPci.Asks(pci[d]) then KPci.Quiet(pci[d], true); result := true
    end
  end;
  if result then inc(pending[d]); told[d] := false end;
  return result
end Claim;

(*@ purpose: Прерывание линии l (кадр frame): ложное (7, 15) -- только подтвердить; иначе
      спрашивать устройства линии, пока просят (Claim), подтвердить линию и, если прервано
      кольцо 3, сразу сказать владельцам.
    pre 20: ((l = Kbd) or (l >= First)) & (l < Lines) & (frame # 0)
    modifies: pending, told, proc, users, alone, процессы, очередь готовых KTask, io
    example: Raise(11, frame) в Line11
*)
procedure Raise(l: integer; frame: longint);
  var a, d, n, pass: integer; hit, any: boolean;
begin
  assert(((l = Kbd) or (l >= First)) & (l < Lines) & (frame # 0), 20);
  a := KPci.Mark(); any := false;
  if ((l = 7) or (l = 15)) & ~KPic.Serving(l) then KPic.Stray(l)
  else
    hit := true; pass := 0;
    (*@ invariant -: устройства, просившие до прохода pass, молчат
        variant: 4 - pass
    *)
    while hit & (pass < 4) & ~alone[l] or (pass = 0) do
      hit := false;
      for d := 0 to Slots - 1 do hit := Claim(d, l) or hit end;
      any := any or hit; inc(pass)
    end;
    KPic.Done(l)
  end;
  KPci.Back(a);
  if any & (Machine.Get64(frame + 8) mod 4 = 3) then n := Deliver() end
end Raise;

(*@ purpose: Прерывание линии 1 (клавиатура, устройство ISA процесса).
    interrupt: IRQ 1, вектор KPic.Base + 1
    modifies: pending, told, proc, процессы, io
*)
procedure Line1(frame: longint);
begin
  Raise(Kbd, frame)
end Line1;

(*@ purpose: Прерывание линии 3.
    interrupt: IRQ 3, вектор KPic.Base + 3
    modifies: pending, told, proc, процессы, io
*)
procedure Line3(frame: longint);
begin
  Raise(3, frame)
end Line3;

(*@ purpose: Прерывание линии 4.
    interrupt: IRQ 4, вектор KPic.Base + 4
    modifies: pending, told, proc, процессы, io
*)
procedure Line4(frame: longint);
begin
  Raise(4, frame)
end Line4;

(*@ purpose: Прерывание линии 5.
    interrupt: IRQ 5, вектор KPic.Base + 5
    modifies: pending, told, proc, процессы, io
*)
procedure Line5(frame: longint);
begin
  Raise(5, frame)
end Line5;

(*@ purpose: Прерывание линии 6.
    interrupt: IRQ 6, вектор KPic.Base + 6
    modifies: pending, told, proc, процессы, io
*)
procedure Line6(frame: longint);
begin
  Raise(6, frame)
end Line6;

(*@ purpose: Прерывание линии 7.
    interrupt: IRQ 7, вектор KPic.Base + 7
    modifies: pending, told, proc, процессы, io
*)
procedure Line7(frame: longint);
begin
  Raise(7, frame)
end Line7;

(*@ purpose: Прерывание линии 8.
    interrupt: IRQ 8, вектор KPic.Base + 8
    modifies: pending, told, proc, процессы, io
*)
procedure Line8(frame: longint);
begin
  Raise(8, frame)
end Line8;

(*@ purpose: Прерывание линии 9.
    interrupt: IRQ 9, вектор KPic.Base + 9
    modifies: pending, told, proc, процессы, io
*)
procedure Line9(frame: longint);
begin
  Raise(9, frame)
end Line9;

(*@ purpose: Прерывание линии 10.
    interrupt: IRQ 10, вектор KPic.Base + 10
    modifies: pending, told, proc, процессы, io
*)
procedure Line10(frame: longint);
begin
  Raise(10, frame)
end Line10;

(*@ purpose: Прерывание линии 11.
    interrupt: IRQ 11, вектор KPic.Base + 11
    modifies: pending, told, proc, процессы, io
*)
procedure Line11(frame: longint);
begin
  Raise(11, frame)
end Line11;

(*@ purpose: Прерывание линии 12.
    interrupt: IRQ 12, вектор KPic.Base + 12
    modifies: pending, told, proc, процессы, io
*)
procedure Line12(frame: longint);
begin
  Raise(12, frame)
end Line12;

(*@ purpose: Прерывание линии 13.
    interrupt: IRQ 13, вектор KPic.Base + 13
    modifies: pending, told, proc, процессы, io
*)
procedure Line13(frame: longint);
begin
  Raise(13, frame)
end Line13;

(*@ purpose: Прерывание линии 14.
    interrupt: IRQ 14, вектор KPic.Base + 14
    modifies: pending, told, proc, процессы, io
*)
procedure Line14(frame: longint);
begin
  Raise(14, frame)
end Line14;

(*@ purpose: Прерывание линии 15.
    interrupt: IRQ 15, вектор KPic.Base + 15
    modifies: pending, told, proc, процессы, io
*)
procedure Line15(frame: longint);
begin
  Raise(15, frame)
end Line15;

(*@ purpose: Обработчик линии l (Kbd или First .. 15).
    pre 20: ((l = Kbd) or (l >= First)) & (l < Lines)
    post 60: result # 0
    modifies: -
    example: Handler(11) = Machine.ProcAdr(Line11)
*)
procedure Handler(l: integer): longint;
  var result: longint;
begin
  assert(((l = Kbd) or (l >= First)) & (l < Lines), 20);
  if l = Kbd then result := Machine.ProcAdr(Line1)
  elsif l = 3 then result := Machine.ProcAdr(Line3)
  elsif l = 4 then result := Machine.ProcAdr(Line4)
  elsif l = 5 then result := Machine.ProcAdr(Line5)
  elsif l = 6 then result := Machine.ProcAdr(Line6)
  elsif l = 7 then result := Machine.ProcAdr(Line7)
  elsif l = 8 then result := Machine.ProcAdr(Line8)
  elsif l = 9 then result := Machine.ProcAdr(Line9)
  elsif l = 10 then result := Machine.ProcAdr(Line10)
  elsif l = 11 then result := Machine.ProcAdr(Line11)
  elsif l = 12 then result := Machine.ProcAdr(Line12)
  elsif l = 13 then result := Machine.ProcAdr(Line13)
  elsif l = 14 then result := Machine.ProcAdr(Line14)
  else result := Machine.ProcAdr(Line15)
  end;
  assert(result # 0, 60);
  return result
end Handler;

(*@ purpose: Простой ядра (обработчик KIdle): если драйвер ждёт прерывания -- ждать в hlt,
      пока о прерывании не будет сказано владельцу; ответ по адресу at -- 1 (задачи
      разбужены), 0 -- ждать нечего. Возвращается с запрещёнными прерываниями, как в
      системном вызове.
    pre 20: at # 0
    modifies: told, proc, users, alone, процессы, очередь готовых KTask, слово по at, io
    example: KIdle.Hook(Machine.ProcAdr(Pump))
*)
procedure Pump(i: integer; at: longint);
  var result: longint;
begin
  assert(at # 0, 20);
  Machine.Cli; result := 0;
  if KProc.Waiting() then
    (*@ invariant -: о новых прерываниях никому не сказано
        variant: -
    *)
    while Deliver() = 0 do Machine.Sti; Machine.Hlt; Machine.Cli end;
    result := 1
  end;
  Machine.Put64(at, result)
end Pump;

(*@ purpose: Шестнадцатеричное число из 4 знаков слова w с позиции at; -1 -- не число.
    pre 20: at >= 0
    post 60: (result >= -1) & (result <= 0FFFFH)
    modifies: -
    example: Hex("pci:1af4:1001", 4) = 1AF4H
*)
procedure Hex(w: array of char; at: integer): integer;
  var result, i, c: integer;
begin
  assert(at >= 0, 20);
  result := 0;
  if at + 4 > len(w) then result := -1 end;
  i := at;
  (*@ invariant -: w[at .. i) -- цифры, result -- их значение
      variant: at + 4 - i
  *)
  while (result >= 0) & (i < at + 4) do
    c := ord(w[i]);
    if (c >= ord("0")) & (c <= ord("9")) then result := result * 16 + c - ord("0")
    elsif (c >= ord("a")) & (c <= ord("f")) then result := result * 16 + c - ord("a") + 10
    elsif (c >= ord("A")) & (c <= ord("F")) then result := result * 16 + c - ord("A") + 10
    else result := -1
    end;
    inc(i)
  end;
  assert((result >= -1) & (result <= 0FFFFH), 60);
  return result
end Hex;

(*@ purpose: Устройство dev (адрес конфигурации) закреплено за живым процессом.
    modifies: proc, ready, users, alone, io
    example: Taken(dev) в Bind
*)
procedure Taken(dev: longint): boolean;
  var result: boolean; d: integer;
begin
  Sweep; result := false;
  for d := 0 to Slots - 1 do result := result or (proc[d] # None) & (pci[d] = dev) end;
  return result
end Taken;

(*@ purpose: Порты [port, port + n) задевают порты ядра (контроллеры прерываний, таймер,
      выход из QEMU, COM1 и COM2, конфигурация PCI) или порты устройства живого процесса.
    pre 20: (port >= 0) & (n > 0)
    modifies: proc, ready, users, alone, io
    example: Clash(3F8H, 8) -- COM1 ядра
*)
procedure Clash(port, n: integer): boolean;
  var result: boolean; d: integer;
begin
  assert((port >= 0) & (n > 0), 20);
  result := (port < 22H) & (port + n > 20H) or (port < 44H) & (port + n > 40H)
    or (port < 0A2H) & (port + n > 0A0H) or (port < 0F8H) & (port + n > 0F4H)
    or (port < 300H) & (port + n > 2F8H) or (port < 400H) & (port + n > 3F8H)
    or (port < 0D00H) & (port + n > 0CF8H);
  Sweep;
  for d := 0 to Slots - 1 do
    if (proc[d] # None) & (ports[d] > 0) then
      result := result or (port < base[d] + ports[d]) & (port + n > base[d])
    end
  end;
  return result
end Clash;

(*@ purpose: Подключить линию устройства d: обработчик (первое устройство линии), счёт
      устройств. Устройство с DisINTx молчит, линия разрешена; без него -- линия только его и
      запрещена. Разрешит устройство (линию) процесс (Unmask). Линия вне First .. 15 или
      занятая устройством без DisINTx -- линии нет (драйвер опрашивает); устройство без
      DisINTx на занятой линии -- ложь (его не дают).
    pre 20: (d >= 0) & (d < Slots) & (proc[d] # None)
    modifies: line, mutes, users, alone, IDT, io
    example: Wire(d) в Take
*)
procedure Wire(d: integer): boolean;
  var result: boolean; l: integer;
begin
  assert((d >= 0) & (d < Slots) & (proc[d] # None), 20);
  mutes[d] := (pci[d] # 0) & KPci.Mutes(pci[d]); l := line[d]; result := true;
  if ((l < First) & ~((l = Kbd) & (pci[d] = 0))) or (l >= Lines) then line[d] := -1
  elsif ~mutes[d] & (users[l] > 0) then result := false; line[d] := -1
  elsif alone[l] then line[d] := -1
  else
    if users[l] = 0 then
      KPic.Route(l, Handler(l));
      if l >= 8 then KPic.Enable(2) end
    end;
    inc(users[l]); alone[l] := ~mutes[d];
    if mutes[d] then KPic.Enable(l) else KPic.Disable(l) end
  end;
  return result
end Wire;

(*@ purpose: Отобразить окна памяти BAR устройства места d в пространство процесса p (окна
      не по целым страницам не даются); результат -- отображено хоть одно.
    pre 20: (d >= 0) & (d < Slots) & (p >= 0)
    modifies: window, span, страницы процесса, io
    example: Windows(d, p) в Take -- virtio 1.0: BAR4
*)
procedure Windows(d, p: integer): boolean;
  var result: boolean; i, k: integer; adr, bytes: longint;
begin
  assert((d >= 0) & (d < Slots) & (p >= 0), 20);
  result := false; i := 0;
  for k := 0 to Bars - 1 do window[d * Bars + k] := 0; span[d * Bars + k] := 0 end;
  (*@ invariant -: BAR до i просмотрены
      variant: Bars - i
  *)
  while i < Bars do
    k := i; i := i + KPci.Bar(pci[d], i, adr, bytes);
    if (bytes >= Page) & (adr mod Page = 0) then
      window[d * Bars + k] := KUser.Device(p, adr, bytes);
      if window[d * Bars + k] # 0 then span[d * Bars + k] := bytes; result := true end
    end
  end;
  return result
end Windows;

(*@ purpose: Отдать свободное место d процессу p с устройством dev (адрес конфигурации): номер
      у процесса, порты BAR0, их число, окна памяти BAR, линия; разрешить декодирование и
      захват шины; с IOMMU -- устройство в домен процесса. Без портов и окон или без линии,
      которую нельзя делить, место остаётся свободным, устройство -- остановленным.
    pre 20: (d >= 0) & (d < Slots) & (proc[d] = None) & (p >= 0)
    modifies: proc, rank, base, ports, line, pci, window, span, mutes, pending, told, users,
      alone, карта портов задачи, страницы процесса, таблицы IOMMU, IDT, io
    example: Take(0, p, dev)
*)
procedure Take(d, p: integer; dev: longint);
  var io, mem: boolean;
begin
  assert((d >= 0) & (d < Slots) & (proc[d] = None) & (p >= 0), 20);
  rank[d] := Count(p); proc[d] := p; pci[d] := dev; pending[d] := 0; told[d] := false;
  base[d] := KPci.Io(dev); ports[d] := KPci.Ports(dev); line[d] := KPci.Irq(dev);
  io := (base[d] > 0) & (ports[d] > 0) & (base[d] + ports[d] <= 10000H);
  if ~io then base[d] := 0; ports[d] := 0 end;
  mem := Windows(d, p);
  if (io or mem) & Wire(d) then
    if io then KUser.Open(p, base[d], ports[d]) end;
    KPci.Decode(dev);
    if KIommu.Present() then KIommu.Attach(dev, p) end
  else proc[d] := None; KPci.Stop(dev)
  end
end Take;

(*@ purpose: Отдать свободное место d процессу p с устройством ISA: порты [port, port + n),
      линия l (-1 -- нет). Порты, задевающие чужие (Clash), или линия, которую нельзя
      делить, -- место остаётся свободным.
    pre 20: (d >= 0) & (d < Slots) & (proc[d] = None) & (p >= 0)
    pre 21: (port > 0) & (n > 0) & (port + n <= 10000H)
    modifies: proc, rank, base, ports, line, pci, window, span, mutes, pending, told, users,
      alone, карта портов задачи, IDT, io
    example: Isa(0, p, 60H, 5, 1) -- клавиатура PS/2
*)
procedure Isa(d, p, port, n, l: integer);
  var k: integer;
begin
  assert((d >= 0) & (d < Slots) & (proc[d] = None) & (p >= 0), 20);
  assert((port > 0) & (n > 0) & (port + n <= 10000H), 21);
  if ~Clash(port, n) then
    rank[d] := Count(p); proc[d] := p; pci[d] := 0; pending[d] := 0; told[d] := false;
    base[d] := port; ports[d] := n; line[d] := l;
    for k := 0 to Bars - 1 do window[d * Bars + k] := 0; span[d * Bars + k] := 0 end;
    if Wire(d) then KUser.Open(p, port, n) else proc[d] := None end
  end
end Isa;

(*@ purpose: Слово w -- устройство ISA "isa:PPPP:NNNN:LLLL" (первый порт, число портов, линия;
      0FFFFh -- линии нет): отдать его процессу p в свободном месте; результат -- слово
      такое (даже если устройство не дано).
    pre 20: p >= 0
    modifies: proc, rank, base, ports, line, pci, window, span, mutes, pending, told, users,
      alone, карта портов задачи, IDT, io
    example: Legacy("isa:0060:0005:0001", p)
*)
procedure Legacy(w: array of char; p: integer): boolean;
  var result: boolean; d, port, n, l: integer;
begin
  assert(p >= 0, 20);
  result := (len(w) >= 18) & (w[0] = "i") & (w[1] = "s") & (w[2] = "a") & (w[3] = ":");
  if result then
    result := (w[8] = ":") & (w[13] = ":") & ((len(w) = 18) or (w[18] = 0X))
  end;
  if result then
    port := Hex(w, 4); n := Hex(w, 9); l := Hex(w, 14); d := 0; Sweep;
    if l = 0FFFFH then l := -1 elsif l < 0 then l := Lines end;   (* не число -- не дать *)
    (*@ invariant -: места до d заняты
        variant: Slots - d
    *)
    while (d < Slots) & (proc[d] # None) do inc(d) end;
    if (port > 0) & (n > 0) & (port + n <= 10000H) & (l >= -1) & (l < Lines) & (d < Slots) then
      Isa(d, p, port, n, l)
    end
  end;
  return result
end Legacy;

(*@ purpose: Слово w строки модуля пускача -- устройство "pci:VVVV:DDDD" (производитель и
      номер, шестнадцатеричные): закрепить следующее такое свободное устройство за процессом
      p (его номер у процесса -- число устройств, полученных раньше). Результат -- истина, если
      слово -- устройство (даже если его нет или мест нет: тогда процесс его не получает).
      Слово "isa:..." -- устройство ISA (Legacy).
    pre 20: p >= 0
    modifies: proc, rank, base, ports, line, pci, mutes, pending, told, users, alone, карта
      портов задачи, IDT, io
    example: Bind("pci:1af4:1001", p) -- диск virtio
*)
procedure Bind*(w: array of char; p: integer): boolean;
  var result, more, isa: boolean; d, v, id: integer; dev: longint;
begin
  assert(p >= 0, 20);
  isa := Legacy(w, p);
  result := ~isa & (len(w) >= 13) & (w[0] = "p") & (w[1] = "c") & (w[2] = "i") & (w[3] = ":");
  if result then result := (w[8] = ":") & ((len(w) = 13) or (w[13] = 0X)) end;
  if result then
    v := Hex(w, 4); id := Hex(w, 9); d := 0; Sweep;
    (*@ invariant -: места до d заняты
        variant: Slots - d
    *)
    while (d < Slots) & (proc[d] # None) do inc(d) end;
    if (v > 0) & (v < 0FFFFH) & (id >= 0) & (d < Slots) then
      dev := 0; more := KPci.After(v, id, dev);
      (*@ invariant -: устройства до dev заняты
          variant: -
      *)
      while more & Taken(dev) do more := KPci.After(v, id, dev) end;
      if more then Take(d, p, dev) end
    end
  end;
  result := result or isa;   (* слово ISA -- тоже устройство, не имя (Launch, KChan.Bind) *)
  return result
end Bind;

(*@ purpose: Первое устройство PCI производителя vendor с номером id закреплено за живым
      процессом -- ядро его не трогает (KStore не пишет на диск драйвера).
    modifies: proc, ready, users, alone, io
    example: Owned(1AF4H, 1001H) -- диск отдан драйверу
*)
procedure Owned*(vendor, id: integer): boolean;
  var result: boolean; dev: longint;
begin
  result := (vendor > 0) & (vendor < 0FFFFH) & (id >= 0) & (id <= 0FFFFH);
  if result then result := KPci.Find(vendor, id, dev) end;
  if result then result := Taken(dev) end;
  return result
end Owned;

(*@ purpose: Сведение об устройстве номер k процесса p: what = 0 -- первый порт, 1 -- число
      портов, 2 -- линия прерывания (-1 -- её нет); what = 3 -- число устройств процесса (k
      не важен); 4 -- слово конфигурации PCI по смещению c (кратно 4, меньше 256); 5 и 6 --
      адрес в процессе и байтов окна памяти BAR номер c (0 -- не память); -1 -- устройства
      нет или what, c неверны (у устройства ISA слова конфигурации нет).
    modifies: proc, ready, users, alone, io
    example: Info(p, 0, 0, 0) = 0C040H; Info(p, 0, 5, 4) = 78000000H
*)
procedure Info*(p: integer; k, what, c: longint): longint;
  var result: longint; d: integer;
begin
  result := -1; d := Slot(p, k);
  if what = 3 then result := Count(p)
  elsif (d # None) & (what <= 2) then
    if what = 0 then result := base[d]
    elsif what = 1 then result := ports[d]
    elsif what = 2 then result := line[d]
    end
  elsif (d # None) & (what = 4) & (c >= 0) & (c < 256) & (c mod 4 = 0) & (pci[d] # 0) then
    result := KPci.Read(pci[d], short(c))
  elsif (d # None) & (what = 5) & (c >= 0) & (c < Bars) then result := window[d * Bars + c]
  elsif (d # None) & (what = 6) & (c >= 0) & (c < Bars) then result := span[d * Bars + c]
  end;
  return result
end Info;

(*@ purpose: Прерываний устройства номер k процесса p с прошлого вопроса (счёт обнуляется);
      -1 -- нет устройства или линии.
    post 60: result >= -1
    modifies: pending, told, proc, ready, users, alone, io
    example: Pending(p, 0) = 1 после прерывания диска
*)
procedure Pending*(p: integer; k: longint): longint;
  var result: longint; d: integer;
begin
  result := -1; d := Slot(p, k);
  if d # None then
    if line[d] >= 0 then result := pending[d]; pending[d] := 0; told[d] := false end
  end;
  assert(result >= -1, 60);
  return result
end Pending;

(*@ purpose: Устройству номер k процесса p снова можно просить прерывания (он снял
      прерывание у устройства): отменить молчание (без DisINTx -- разрешить линию); ложь --
      нет устройства или линии.
    modifies: proc, ready, users, alone, io
    example: Unmask(p, 0) после чтения причины прерывания
*)
procedure Unmask*(p: integer; k: longint): boolean;
  var result: boolean; d: integer;
begin
  result := false; d := Slot(p, k);
  if d # None then
    result := line[d] >= 0;
    if result & mutes[d] then KPci.Quiet(pci[d], false)
    elsif result then KPic.Enable(line[d])
    end
  end;
  return result
end Unmask;

(*@ purpose: Обработчик конца процесса p (KUser.Gone; x не важен): остановить и освободить
      его устройства до уборки за ним -- их буферы DMA сейчас освободятся.
    modifies: proc, ready, users, alone, таблицы IOMMU, io
    example: KUser.Gone(Machine.ProcAdr(Gone))
*)
procedure Gone(p: integer; x: longint);
  var d: integer;
begin
  Init;
  for d := 0 to Slots - 1 do
    if (proc[d] = p) & (p # None) then Free(d) end
  end
end Gone;

begin
  KIdle.Hook(Machine.ProcAdr(Pump)); KUser.Gone(Machine.ProcAdr(Gone))
end KDev.
