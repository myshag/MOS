(*@ module: KDev
    kind: system
    purpose: Устройства процессов-драйверов (docs/KERNEL.md, раздел 18): драйвер -- процесс
      кольца 3, ядро только отдаёт ему устройства PCI. Пускач закрепляет устройство за
      процессом словом "pci:VVVV:DDDD" (Bind; слов может быть несколько -- устройства 0, 1, ...
      процесса): процессу открываются порты BAR0 устройства (карта портов задачи,
      KUser.Open) и его линия прерывания. Прерывание ядро не обслуживает: оно заставляет
      устройство замолчать, считает прерывание и будит процесс (KProc.Signal); процесс узнаёт
      число прерываний (Pending), снимает прерывание у устройства и разрешает ему снова
      просить (Unmask). Буферы для DMA процесс берёт в обменной куче (KXMem.Buffer): она
      отображена в ядре сама на себя, поэтому её адрес -- физический.
    note: Линию делят устройства PCI 2.3: каждое умеет молчать (бит DisINTx, KPci.Quiet) и
      говорит, что просит прерывания (KPci.Asks). Обработчик линии спрашивает все её
      устройства, просящим велит молчать и отмечает прерывание, пока просящих нет; линия при
      этом разрешена всегда. Устройство без DisINTx держит линию одно (alone): тогда при
      прерывании запрещается вся линия (KPic.Disable). Обработчики есть у линий First .. 15
      (0 -- таймер, 1 -- клавиатура, 2 -- каскад); у 7 и 15 ложное прерывание (KPic.Serving)
      только подтверждается. Устройство без линии драйвер опрашивает. Разбудить процесс можно,
      только если прерывание пришло в кольце 3 (очередь задач ядра тогда согласована, как
      при вытеснении); иначе прерывание ждёт Deliver: его зовут тик таймера в кольце 3 (KSys)
      и простой ядра (Pump -- обработчик KIdle). Pump ждёт прерываний в hlt, пока
      какой-нибудь драйвер спит в ожидании устройства (KProc.Waiting), -- иначе простой ядра
      -- взаимная блокировка, как раньше. Владелец кончился -- устройство останавливается
      (KPci.Stop: ни портов, ни DMA, молчит), место освобождается (Sweep). Обработчик
      сохраняет порт адреса конфигурации PCI (KPci.Mark, Back).
*)
module KDev;

import KIdle, KIdt, KPci, KPic, KProc, KUser, Machine;

const
  Slots = 64;           (* устройств процессов *)
  Lines = 16;           (* линий прерываний контроллера *)
  First = 3;            (* первая линия с обработчиком *)
  None = -1;

var
  proc, rank: array Slots of integer;   (* процесс (None -- место свободно), номер у него *)
  base, ports, line: array Slots of integer;   (* порты, их число, линия (-1 -- нет) *)
  pci: array Slots of longint;          (* адрес конфигурации устройства *)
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

(*@ purpose: Освободить место d: остановить устройство, снять его с линии (последнее --
      запретить линию).
    pre 20: (d >= 0) & (d < Slots) & (proc[d] # None)
    modifies: proc, users, alone, io
    example: Free(d) -- процесс устройства кончился
*)
procedure Free(d: integer);
  var l: integer;
begin
  assert((d >= 0) & (d < Slots) & (proc[d] # None), 20);
  KPci.Stop(pci[d]); l := line[d];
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
    pre 20: (l >= First) & (l < Lines) & (frame # 0)
    modifies: pending, told, proc, users, alone, процессы, очередь готовых KTask, io
    example: Raise(11, frame) в Line11
*)
procedure Raise(l: integer; frame: longint);
  var a, d, n, pass: integer; hit, any: boolean;
begin
  assert((l >= First) & (l < Lines) & (frame # 0), 20);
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

(*@ purpose: Обработчик линии l (First .. 15).
    pre 20: (l >= First) & (l < Lines)
    post 60: result # 0
    modifies: -
    example: Handler(11) = Machine.ProcAdr(Line11)
*)
procedure Handler(l: integer): longint;
  var result: longint;
begin
  assert((l >= First) & (l < Lines), 20);
  if l = 3 then result := Machine.ProcAdr(Line3)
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
  mutes[d] := KPci.Mutes(pci[d]); l := line[d]; result := true;
  if (l < First) or (l >= Lines) then line[d] := -1
  elsif ~mutes[d] & (users[l] > 0) then result := false; line[d] := -1
  elsif alone[l] then line[d] := -1
  else
    if users[l] = 0 then
      KIdt.Set(KPic.Base + l, Handler(l), 0);
      if l >= 8 then KPic.Enable(2) end
    end;
    inc(users[l]); alone[l] := ~mutes[d];
    if mutes[d] then KPic.Enable(l) else KPic.Disable(l) end
  end;
  return result
end Wire;

(*@ purpose: Отдать свободное место d процессу p с устройством dev (адрес конфигурации): номер
      у процесса, порты BAR0 (разрешить порты и захват шины), их число, линия. Без портов или
      без линии, которую нельзя делить, место остаётся свободным, устройство -- остановленным.
    pre 20: (d >= 0) & (d < Slots) & (proc[d] = None) & (p >= 0)
    modifies: proc, rank, base, ports, line, pci, mutes, pending, told, users, alone, карта
      портов задачи, IDT, io
    example: Take(0, p, dev)
*)
procedure Take(d, p: integer; dev: longint);
begin
  assert((d >= 0) & (d < Slots) & (proc[d] = None) & (p >= 0), 20);
  rank[d] := Count(p); proc[d] := p; pci[d] := dev; pending[d] := 0; told[d] := false;
  base[d] := KPci.Io(dev); ports[d] := KPci.Ports(dev); line[d] := KPci.Irq(dev);
  if (base[d] > 0) & (ports[d] > 0) & (base[d] + ports[d] <= 10000H) then
    if Wire(d) then KUser.Open(p, base[d], ports[d]) else proc[d] := None; KPci.Stop(dev) end
  else proc[d] := None; KPci.Stop(dev)
  end
end Take;

(*@ purpose: Слово w строки модуля пускача -- устройство "pci:VVVV:DDDD" (производитель и
      номер, шестнадцатеричные): закрепить следующее такое свободное устройство за процессом
      p (его номер у процесса -- число устройств, полученных раньше). Результат -- истина, если
      слово -- устройство (даже если его нет или мест нет: тогда процесс его не получает).
    pre 20: p >= 0
    modifies: proc, rank, base, ports, line, pci, mutes, pending, told, users, alone, карта
      портов задачи, IDT, io
    example: Bind("pci:1af4:1001", p) -- диск virtio
*)
procedure Bind*(w: array of char; p: integer): boolean;
  var result, more: boolean; d, v, id: integer; dev: longint;
begin
  assert(p >= 0, 20);
  result := (len(w) >= 13) & (w[0] = "p") & (w[1] = "c") & (w[2] = "i") & (w[3] = ":");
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
      не важен); -1 -- устройства нет или what неверен.
    modifies: proc, ready, users, alone, io
    example: Info(p, 0, 0) = 0C040H
*)
procedure Info*(p: integer; k, what: longint): longint;
  var result: longint; d: integer;
begin
  result := -1; d := Slot(p, k);
  if what = 3 then result := Count(p)
  elsif d # None then
    if what = 0 then result := base[d]
    elsif what = 1 then result := ports[d]
    elsif what = 2 then result := line[d]
    end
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

begin
  KIdle.Hook(Machine.ProcAdr(Pump))
end KDev.
