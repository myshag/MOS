(*@ module: KUser
    kind: system
    purpose: Процессы ядра (docs/KERNEL.md, раздел 11): процесс -- образ, собранный okc для
      кольца 3 (kernel/user), в своём адресном пространстве KVm. Start создаёт процесс из
      образа в памяти, его задача ядра (Run) строит пространство, копирует образ и входит в
      кольцо 3; Fault -- отказы страниц процесса (куча и стек -- по требованию, остальное --
      ловушка процесса); Exit -- конец процесса с кодом: ядро убирает за ним в обменной куче
      (KChan.Reap: имена, объекты, концы каналов -- K-4) и проверяет, не спят ли остальные
      навсегда (KProc.End, K-19).
    note: Пространство процесса [KVm.Low, KVm.High): образ с адреса Low (заголовок Head:
      Magic, вход, конец данных файла, конец bss, okc_main -- его пишет kernel/user/user.ld),
      куча [HeapLow, HeapHigh) и стек [StackLow, KVm.High) -- страницы при первом обращении,
      под стеком -- сторожевая область Guard (отказ в ней -- stack overflow). Процесс --
      одна задача ядра; задачи программы (spawn) переключает её собственный KTask в кольце 3.
      Процесс кончается вызовом Exit (halt, ловушка, конец программы) или исключением; его
      пространство освобождается, код остаётся в codes. Регистры устройств процесса-драйвера
      (Device, KDev) отображаются в его пространство в окно [HeapHigh, StackLow - Guard)
      подряд; перед уборкой за кончившимся процессом ядро зовёт обработчик Gone (KDev
      останавливает его устройства до освобождения их буферов DMA).
*)
module KUser;

import KChan, KCpu, KProc, KTask, KTrap, KVm, Machine;

const
  Max* = KProc.Max;                 (* процессов *)
  None* = -1;                       (* нет процесса *)
  Tasks = KTask.Max;
  Magic* = 31534F4DH;               (* "MOS1" -- первое слово образа *)
  Head = 40;                        (* заголовок образа *)
  HeapLow* = 48000000H;             (* куча процесса *)
  HeapHigh* = 78000000H;
  StackLow = 7F800000H;             (* стек: 8 МиБ под KVm.High *)
  Guard = 200000H;                  (* сторожевая область под стеком *)
  Page = 1000H;
  Running = 1; Done = 2;            (* состояния процесса *)

var
  state, codes: array Max of integer;         (* состояние, код конца *)
  image, bytes, space: array Max of longint;  (* образ в памяти ядра, его длина, CR3 *)
  owner: array Tasks of integer;              (* процесс задачи ядра + 1 (0 -- нет) *)
  kernel: longint;                            (* запись каталога ядра для KVm.New *)
  mmio: array Max of longint;                 (* окно устройств процесса: свободно с mmio *)
  gone: longint;                              (* обработчик конца процесса (0 -- нет) *)

(*@ purpose: Процесс текущей задачи (None -- задача ядра).
    post 60: (result = None) or (result >= 0) & (result < Max)
    modifies: -
    example: Current() в KSys
*)
procedure Current*(): integer;
  var result: integer;
begin
  result := owner[KTask.Current()] - 1;
  assert((result = None) or (result >= 0) & (result < Max), 60);
  return result
end Current;

(*@ purpose: Заголовок образа a длины n верен: Magic, вход и концы внутри [Low, HeapLow),
      файл не короче данных.
    modifies: -
    example: Valid(образ) -- первое слово 31534F4DH
*)
procedure Valid(a, n: longint): boolean;
  var result: boolean; entry, load, bss: longint;
begin
  result := (a > 0) & (n >= Head) & (Machine.Get64(a) = Magic);
  if result then
    entry := Machine.Get64(a + 8); load := Machine.Get64(a + 16); bss := Machine.Get64(a + 24);
    result := (entry >= KVm.Low) & (entry < load) & (load <= bss) & (bss <= HeapLow)
      & (load - KVm.Low <= n)
  end;
  return result
end Valid;

(*@ purpose: Конец текущего процесса с кодом status: убрать за ним в обменной куче (K-4),
      освободить его пространство, отметить код и кончить его задачу. Не возвращается.
    pre 20: Current() # None
    modifies: state, codes, space, owner, имена, каналы, память области, процессы, страницы,
      задачи, io
    example: Exit(0) -- системный вызов Exit
*)
procedure Exit*(status: integer);
  var p: integer;
begin
  assert(Current() # None, 20);
  p := Current();
  if gone # 0 then Machine.CallIP(gone, p, 0) end;
  KChan.Reap(p + 2);
  KTask.Leave; KVm.Free(space[p]); space[p] := 0;
  state[p] := Done; codes[p] := status; owner[KTask.Current()] := 0;
  KProc.End(p);
  Machine.Sti;
  KTask.Exit
end Exit;

(*@ purpose: Задача ядра процесса: пространство, образ (страницы для образа и bss, копия
      файла), вход в кольцо 3 на вход образа со стеком под KVm.High. Не возвращается.
    pre 20: Current() # None
    modifies: space, страницы, CR3, TSS, io
    example: Machine.ProcAdr(Run) -- переходник задачи в Start
*)
procedure Run;
  var p: integer; va, bss, page: longint;
begin
  assert(Current() # None, 20);
  p := Current();
  KTask.Enter(space[p]);
  bss := Machine.Get64(image[p] + 24); va := KVm.Low;
  (*@ invariant -: страницы [Low, va) образа отображены
      variant: bss - va
  *)
  while va < bss do page := KVm.Map(space[p], va, true); va := va + Page end;
  Machine.Copy(image[p], KVm.Low, Machine.Get64(image[p] + 16) - KVm.Low);
  Machine.User(Machine.Get64(image[p] + 8), KVm.High - 8, KCpu.UserCode, KCpu.UserData)
end Run;

(*@ purpose: Новый процесс из образа a длины n (образ остаётся на месте, процесс получает
      копию); результат -- номер процесса, None -- образ неверен или мест нет. Процесс
      начнётся, когда его задача получит процессор.
    modifies: state, codes, image, bytes, owner, kernel, процессы, задачи, память кучи
    example: Start(модуль Multiboot) = 0
*)
procedure Start*(a, n: longint): integer;
  var result: integer;
begin
  result := 0;
  (*@ invariant -: места до result заняты
      variant: Max - result
  *)
  while (result < Max) & (state[result] # 0) do inc(result) end;
  if (result = Max) or ~Valid(a, n) then result := None
  else
    if kernel = 0 then
      KVm.Window(Machine.ReadCR(3)); kernel := KVm.Kernel(Machine.ReadCR(3));
      KTask.Kernel(KCpu.Rsp0()); KTask.IoMap(KCpu.IoMap())
    end;
    state[result] := Running; codes[result] := 0; image[result] := a; bytes[result] := n;
    space[result] := KVm.New(kernel); mmio[result] := HeapHigh;
    KProc.Begin(result);
    KTask.Spawn(Machine.ProcAdr(Run), 0); owner[KTask.Newest()] := result + 1
  end;
  return result
end Start;

(*@ purpose: Открыть процессу p кольцу 3 порты [port, port + n) (устройство процесса-драйвера,
      KDev): в карте портов его задачи (KTask.Open).
    pre 20: (p >= 0) & (p < Max) & (state[p] = Running)
    pre 21: (port >= 0) & (n > 0) & (port + n <= 10000H)
    modifies: карта портов задачи, память кучи
    example: Open(p, 0C040H, 64) в KDev.Bind
*)
procedure Open*(p, port, n: integer);
  var t: integer;
begin
  assert((p >= 0) & (p < Max) & (state[p] = Running), 20);
  assert((port >= 0) & (n > 0) & (port + n <= 10000H), 21);
  for t := 1 to Tasks - 1 do
    if owner[t] = p + 1 then KTask.Open(t, port, n) end
  end
end Open;

(*@ purpose: Отобразить регистры устройства [pa, pa + n) (окно памяти BAR) в пространство
      процесса p (для кольца 3, без кэша); результат -- их адрес в процессе, 0 -- окно
      устройств процесса кончилось.
    pre 20: (p >= 0) & (p < Max) & (state[p] = Running) & (space[p] # 0)
    pre 21: (pa > 0) & (pa mod Page = 0) & (n > 0) & (n mod Page = 0)
    post 60: (result = 0) or (result >= HeapHigh) & (result mod Page = 0)
    modifies: mmio, страницы
    example: Device(p, 0FEBF0000H, 4000H) = 78000000H -- первое устройство процесса
*)
procedure Device*(p: integer; pa, n: longint): longint;
  var result, i: longint;
begin
  assert((p >= 0) & (p < Max) & (state[p] = Running) & (space[p] # 0), 20);
  assert((pa > 0) & (pa mod Page = 0) & (n > 0) & (n mod Page = 0), 21);
  result := 0;
  if mmio[p] <= StackLow - Guard - n then
    result := mmio[p]; mmio[p] := mmio[p] + n;
    for i := 0 to n div Page - 1 do KVm.Device(space[p], result + i * Page, pa + i * Page) end
  end;
  assert((result = 0) or (result >= HeapHigh) & (result mod Page = 0), 60);
  return result
end Device;

(*@ purpose: Обработчик конца процесса: процедура fn(p: integer; x: longint), её ядро зовёт
      (Machine.CallIP) в задаче кончающегося процесса p до уборки за ним (KDev).
    pre 20: fn # 0
    modifies: gone
    example: Gone(Machine.ProcAdr(KDev.Gone))
*)
procedure Gone*(fn: longint);
begin
  assert(fn # 0, 20);
  gone := fn
end Gone;

(*@ purpose: n байтов с адреса a лежат в пространстве процесса [KVm.Low, KVm.High) (страниц
      может ещё не быть -- их даст отказ страницы, Fault).
    modifies: -
    example: Span(буфер Write, 5)
*)
procedure Span*(a, n: longint): boolean;
  var result: boolean;
begin
  result := (n >= 0) & (a >= KVm.Low) & (a <= KVm.High - n);
  return result
end Span;

(*@ purpose: n байтов с адреса a выровнены по 8 и лежат в данных образа текущего процесса
      [KVm.Low, конец bss) -- их страницы отображены всегда.
    pre 20: n > 0
    modifies: -
    example: Inside(адрес переменной KIdle.depth, 8)
*)
procedure Inside*(a, n: longint): boolean;
  var result: boolean; p: integer;
begin
  assert(n > 0, 20);
  p := Current();
  result := (p # None) & (a >= KVm.Low) & (a mod 8 = 0);
  if result then result := (space[p] # 0) & (a <= Machine.Get64(image[p] + 24) - n) end;
  return result
end Inside;

(*@ purpose: Код конца процесса p (0 -- ещё работает или кончился успешно).
    pre 20: (p >= 0) & (p < Max)
    modifies: -
    example: Status(0) = 2 после ловушки
*)
procedure Status*(p: integer): integer;
  var result: integer;
begin
  assert((p >= 0) & (p < Max), 20);
  result := codes[p];
  return result
end Status;

(*@ purpose: Отказ страницы по адресу addr процесса p можно закрыть новой страницей: она не
      отображена (бит 0 кода ошибки code -- 0) и лежит в куче или стеке.
    pre 20: (p >= 0) & (p < Max)
    modifies: -
    example: Demand(p, HeapLow + 10, 6) -- запись в новую страницу кучи
*)
procedure Demand(p: integer; addr, code: longint): boolean;
  var result: boolean;
begin
  assert((p >= 0) & (p < Max), 20);
  result := (code mod 2 = 0) & (space[p] # 0)
    & ((addr >= HeapLow) & (addr < HeapHigh) or (addr >= StackLow) & (addr < KVm.High));
  return result
end Demand;

(*@ purpose: Исключение номер vector (кадр frame, код ошибки code): если его вызвал процесс
      (в кольце 3 или ядро -- по адресу процесса), закрыть отказ страницы новой страницей
      (результат -- истина) или сообщить в COM2 и кончить процесс с кодом 2 (не
      возвращается); ложь -- исключение ядра (KTrap.Fault).
    pre 20: (vector >= 0) & (vector < 32) & (frame # 0)
    modifies: страницы, state, codes, space, owner, задачи, io
    example: KIdt.PageFault: if ~KUser.Fault(14, frame, code) then KTrap.Fault(...) end
*)
procedure Fault*(vector: integer; frame, code: longint): boolean;
  var result, user: boolean; p: integer; addr, page: longint;
begin
  assert((vector >= 0) & (vector < 32) & (frame # 0), 20);
  result := false; p := Current(); addr := 0;
  if vector = 14 then addr := Machine.ReadCR(2) end;
  user := Machine.Get64(frame + 8) mod 4 = 3;
  if (p # None) & (user or (vector = 14) & (addr >= KVm.Low) & (addr < KVm.High)) then
    if (vector = 14) & Demand(p, addr, code) then
      page := KVm.Map(space[p], addr div Page * Page, true); result := true
    else
      KTrap.Report(vector, frame, code, addr,
        (vector = 14) & (addr >= StackLow - Guard) & (addr < StackLow));
      Exit(2)
    end
  end;
  return result
end Fault;

end KUser.
