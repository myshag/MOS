(*@ module: KDev
    kind: system
    purpose: Устройства процессов-драйверов (docs/KERNEL.md, раздел 18): драйвер -- процесс
      кольца 3, ядро только отдаёт ему устройство PCI. Пускач закрепляет устройство за
      процессом словом "pci:VVVV:DDDD" (Bind): процессу открываются порты BAR0 устройства (карта
      портов TSS, KTask.Ports) и его линия прерывания. Прерывание линии ядро не обслуживает:
      оно запрещает линию, считает прерывание и будит процесс (KProc.Signal); процесс узнаёт
      число прерываний (Pending), снимает прерывание у устройства и снова разрешает линию
      (Unmask). Буферы для DMA процесс берёт в обменной куче (KXMem.Buffer): она отображена в
      ядре сама на себя, поэтому её адрес -- физический.
    note: Устройств -- не больше Slots, у процесса -- одно, у линии -- один владелец (общие
      линии -- позже). Обработчики есть у линий 5, 9, 10 и 11 (их даёт PCI в QEMU).
      Разбудить процесс можно, только если прерывание пришло в кольце 3 (очередь задач ядра
      тогда согласована, как при вытеснении); иначе прерывание ждёт Deliver: его зовут тик
      таймера в кольце 3 (KSys) и простой ядра (Pump -- обработчик KIdle). Pump ждёт
      прерываний в hlt, пока какой-нибудь драйвер спит в ожидании устройства (KProc.Waiting),
      -- иначе простой ядра -- взаимная блокировка, как раньше. Владелец кончился -- линия
      остаётся запрещённой, устройство освобождается (Deliver, Bind).
*)
module KDev;

import KIdle, KIdt, KPci, KPic, KProc, KUser, Machine;

const
  Slots = 4;            (* устройств процессов *)
  Map = 8192;           (* байтов карты портов (KCpu.MapSize) *)
  Words = Map div 8;
  Lines = 16;           (* линий прерываний контроллера *)
  None = -1;

var
  proc, base, ports, line: array Slots of integer;   (* процесс, порты, их число, линия *)
  pci: array Slots of longint;                       (* адрес конфигурации устройства *)
  maps: array Slots * Words of longint;              (* карты портов процессов *)
  holder: array Lines of integer;    (* устройство линии + 1 (0 -- нет) *)
  pending: array Lines of longint;   (* прерываний линии, о которых процесс не спросил *)
  told: array Lines of boolean;      (* о них процессу уже сказали (KProc.Signal) *)
  ready: boolean;                    (* таблицы начаты *)

(*@ purpose: Начать таблицы при первом обращении: устройств нет.
    modifies: proc, ready
    example: Init в начале Bind
*)
procedure Init;
  var d: integer;
begin
  if ~ready then
    for d := 0 to Slots - 1 do proc[d] := None end;
    ready := true
  end
end Init;

(*@ purpose: Освободить устройства кончившихся процессов.
    modifies: proc, ready
    example: Sweep в Slot и Taken
*)
procedure Sweep;
  var d: integer;
begin
  Init;
  for d := 0 to Slots - 1 do
    if proc[d] # None then
      if ~KProc.Alive(proc[d]) then proc[d] := None end
    end
  end
end Sweep;

(*@ purpose: Устройство живого процесса p (None -- нет).
    modifies: proc, ready
    example: Slot(KUser.Current())
*)
procedure Slot(p: integer): integer;
  var result, d: integer;
begin
  Sweep; result := None;
  for d := 0 to Slots - 1 do
    if (proc[d] = p) & (p # None) then result := d end
  end;
  return result
end Slot;

(*@ purpose: Сказать владельцам линий о новых прерываниях (KProc.Signal); результат -- скольким
      сказано. Линия кончившегося владельца остаётся запрещённой и освобождается. Зовётся,
      когда очередь задач ядра согласована: из кольца 3 или из простоя.
    post 60: result >= 0
    modifies: holder, told, proc, процессы, очередь готовых KTask
    example: n := Deliver() в Pump
*)
procedure Deliver*(): integer;
  var result, l, d: integer;
begin
  result := 0;
  for l := 0 to Lines - 1 do
    if holder[l] # 0 then
      d := holder[l] - 1;
      if ~KProc.Alive(proc[d]) then holder[l] := 0; proc[d] := None
      elsif (pending[l] > 0) & ~told[l] then
        told[l] := true; KProc.Signal(proc[d]); inc(result)
      end
    end
  end;
  assert(result >= 0, 60);
  return result
end Deliver;

(*@ purpose: Прерывание линии l (кадр frame): запретить линию, подтвердить её, счесть
      прерывание; если прервано кольцо 3 -- сразу сказать владельцу.
    pre 20: (l >= 0) & (l < Lines) & (frame # 0)
    modifies: pending, told, holder, proc, процессы, очередь готовых KTask, io
    example: Raise(11, frame) в Line11
*)
procedure Raise(l: integer; frame: longint);
  var n: integer;
begin
  assert((l >= 0) & (l < Lines) & (frame # 0), 20);
  KPic.Disable(l); KPic.Done(l); inc(pending[l]); told[l] := false;
  if Machine.Get64(frame + 8) mod 4 = 3 then n := Deliver() end
end Raise;

(*@ purpose: Прерывание линии 5.
    interrupt: IRQ 5, вектор KPic.Base + 5
    modifies: pending, told, holder, proc, процессы, io
*)
procedure Line5(frame: longint);
begin
  Raise(5, frame)
end Line5;

(*@ purpose: Прерывание линии 9.
    interrupt: IRQ 9, вектор KPic.Base + 9
    modifies: pending, told, holder, proc, процессы, io
*)
procedure Line9(frame: longint);
begin
  Raise(9, frame)
end Line9;

(*@ purpose: Прерывание линии 10.
    interrupt: IRQ 10, вектор KPic.Base + 10
    modifies: pending, told, holder, proc, процессы, io
*)
procedure Line10(frame: longint);
begin
  Raise(10, frame)
end Line10;

(*@ purpose: Прерывание линии 11.
    interrupt: IRQ 11, вектор KPic.Base + 11
    modifies: pending, told, holder, proc, процессы, io
*)
procedure Line11(frame: longint);
begin
  Raise(11, frame)
end Line11;

(*@ purpose: Обработчик линии l (0 -- у линии его нет).
    modifies: -
    example: Handler(11) = Machine.ProcAdr(Line11)
*)
procedure Handler(l: integer): longint;
  var result: longint;
begin
  result := 0;
  if l = 5 then result := Machine.ProcAdr(Line5)
  elsif l = 9 then result := Machine.ProcAdr(Line9)
  elsif l = 10 then result := Machine.ProcAdr(Line10)
  elsif l = 11 then result := Machine.ProcAdr(Line11)
  end;
  return result
end Handler;

(*@ purpose: Простой ядра (обработчик KIdle): если драйвер ждёт прерывания -- ждать в hlt,
      пока о прерывании не будет сказано владельцу; ответ по адресу at -- 1 (задачи
      разбужены), 0 -- ждать нечего. Возвращается с запрещёнными прерываниями, как в
      системном вызове.
    pre 20: at # 0
    modifies: holder, told, proc, процессы, очередь готовых KTask, слово по at, io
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
    modifies: proc, ready
    example: Taken(dev) в Bind
*)
procedure Taken(dev: longint): boolean;
  var result: boolean; d: integer;
begin
  Sweep; result := false;
  for d := 0 to Slots - 1 do result := result or (proc[d] # None) & (pci[d] = dev) end;
  return result
end Taken;

(*@ purpose: Открыть устройству d порты [base, base + ports) в его карте и отдать карту
      процессу; занять его линию (запрещённой: её разрешит процесс).
    pre 20: (d >= 0) & (d < Slots) & (proc[d] # None)
    modifies: maps, holder, pending, told, карта портов задачи, IDT, io
    example: Grant(0)
*)
procedure Grant(d: integer);
  var m, port, a, bit: longint; l: integer;
begin
  assert((d >= 0) & (d < Slots) & (proc[d] # None), 20);
  m := Machine.Adr(maps) + d * Map; Machine.Fill(m, Map, 0FFH);
  for port := base[d] to base[d] + ports[d] - 1 do
    a := m + port div 8; bit := ash(1, short(port mod 8));
    Machine.Put8(a, Machine.Get8(a) - Machine.Get8(a) div bit mod 2 * bit)
  end;
  KUser.Ports(proc[d], m);
  l := line[d];
  if (l >= 0) & (Handler(l) # 0) & (holder[l] = 0) then
    holder[l] := d + 1; pending[l] := 0; told[l] := false;
    KPic.Disable(l); KIdt.Set(KPic.Base + l, Handler(l), 0);
    if l >= 8 then KPic.Enable(2) end
  else line[d] := -1
  end
end Grant;

(*@ purpose: Отдать свободное место d процессу p с устройством dev (адрес конфигурации):
      порты BAR0 (разрешить порты и захват шины), их число, линия; без портов -- место
      остаётся свободным.
    pre 20: (d >= 0) & (d < Slots) & (proc[d] = None) & (p >= 0)
    modifies: proc, base, ports, line, pci, maps, holder, pending, told, карта портов задачи,
      IDT, io
    example: Claim(0, p, dev)
*)
procedure Claim(d, p: integer; dev: longint);
begin
  assert((d >= 0) & (d < Slots) & (proc[d] = None) & (p >= 0), 20);
  proc[d] := p; pci[d] := dev; base[d] := KPci.Io(dev); ports[d] := KPci.Ports(dev);
  line[d] := KPci.Irq(dev);
  if (base[d] > 0) & (ports[d] > 0) & (base[d] + ports[d] <= 10000H) then Grant(d)
  else proc[d] := None
  end
end Claim;

(*@ purpose: Слово w строки модуля пускача -- устройство "pci:VVVV:DDDD" (производитель и
      номер, шестнадцатеричные): закрепить первое такое свободное устройство за процессом p.
      Результат -- истина, если слово -- устройство (даже если его нет или мест нет: тогда
      процесс устройства не получает).
    pre 20: p >= 0
    modifies: proc, base, ports, line, pci, maps, holder, pending, told, карта портов задачи,
      IDT, io
    example: Bind("pci:1af4:1001", p) -- диск virtio
*)
procedure Bind*(w: array of char; p: integer): boolean;
  var result: boolean; d, v, id: integer; dev: longint;
begin
  assert(p >= 0, 20);
  result := (len(w) >= 13) & (w[0] = "p") & (w[1] = "c") & (w[2] = "i") & (w[3] = ":");
  if result then result := (w[8] = ":") & ((len(w) = 13) or (w[13] = 0X)) end;
  if result & (Slot(p) = None) then
    v := Hex(w, 4); id := Hex(w, 9); d := 0;
    (*@ invariant -: места до d заняты
        variant: Slots - d
    *)
    while (d < Slots) & (proc[d] # None) do inc(d) end;
    if (v > 0) & (v < 0FFFFH) & (id >= 0) & (d < Slots) then
      if KPci.Find(v, id, dev) & ~Taken(dev) then Claim(d, p, dev) end
    end
  end;
  return result
end Bind;

(*@ purpose: Первое устройство PCI производителя vendor с номером id закреплено за живым
      процессом -- ядро его не трогает (KStore не пишет на диск драйвера).
    modifies: proc, io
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

(*@ purpose: Сведение об устройстве процесса p: what = 0 -- первый порт, 1 -- число портов,
      2 -- линия прерывания (-1 -- её нет); -1 -- устройства нет или what неверен.
    modifies: proc
    example: Info(p, 0) = 0C040H
*)
procedure Info*(p: integer; what: longint): longint;
  var result: longint; d: integer;
begin
  result := -1; d := Slot(p);
  if d # None then
    if what = 0 then result := base[d]
    elsif what = 1 then result := ports[d]
    elsif what = 2 then result := line[d]
    end
  end;
  return result
end Info;

(*@ purpose: Прерываний линии устройства процесса p с прошлого вопроса (счёт обнуляется);
      -1 -- нет устройства или линии.
    post 60: result >= -1
    modifies: pending, told, proc
    example: Pending(p) = 1 после прерывания диска
*)
procedure Pending*(p: integer): longint;
  var result: longint; d, l: integer;
begin
  result := -1; d := Slot(p);
  if d # None then
    l := line[d];
    if l >= 0 then result := pending[l]; pending[l] := 0; told[l] := false end
  end;
  assert(result >= -1, 60);
  return result
end Pending;

(*@ purpose: Разрешить линию устройства процесса p (он снял прерывание у устройства); ложь --
      нет устройства или линии.
    modifies: proc, io
    example: Unmask(p) после чтения причины прерывания
*)
procedure Unmask*(p: integer): boolean;
  var result: boolean; d: integer;
begin
  result := false; d := Slot(p);
  if d # None then
    result := line[d] >= 0;
    if result then KPic.Enable(line[d]) end
  end;
  return result
end Unmask;

begin
  KIdle.Hook(Machine.ProcAdr(Pump))
end KDev.
