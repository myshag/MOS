(*@ module: KSys
    kind: system
    purpose: Системные вызовы процессов (docs/KERNEL.md, раздел 11): okc_syscall -- его
      вызывает вход syscall (Machine.SysEntry) с номером и аргументами из регистров
      процесса. Exit (0) -- конец процесса, Write (1) -- вывод байтов в COM1 (fd 1) или COM2
      (fd 2), Now (2) -- миллисекунды таймера; для обменной кучи и каналов между процессами
      (раздел 12): Self (3) -- номер процесса, Exchange (4) -- начало (a = 0) или конец
      (a = 1) обменной кучи, Signal (5) -- разбудить процесс a, SignalAll (6) -- все
      процессы, кроме a, Sleep (7) -- спать, пока счётчик пробуждений равен a (b # 0 --
      сервис ждёт клиентов; результат -- новый счётчик, -1 при взаимной блокировке или -2,
      если сервису пора кончиться, KProc.Sleep); Quiet (8) -- адрес a вложенности участков
      обменной области процесса (KIdle.Begin); Save (9) и Load (10) -- состояние сервиса на
      диске под ключом a длины b, данные -- c, длина (наибольшая длина) -- d (KStore:
      результат Save -- 0, Load -- длина данных; -1 -- не вышло). Тело модуля ставит
      обработчик тика таймера: тик, прервавший процесс в кольце 3, -- KProc.Tick
      (вытеснение, docs/KERNEL.md, раздел 15).
    note: Адреса процесса проверяются: буферы Write, Save, Load -- внутри пространства
      процесса (KUser.Span); на время Save и Load прерывания разрешены (диск будит hlt);
      страницы
      кучи и стека, которых ещё нет, даёт отказ страницы (KUser.Fault), чужой адрес --
      ловушка процесса. Неизвестный номер или неверный аргумент -- результат -1.
*)
module KSys;

import KMem, KProc, KStore, KTimer, KUser, Machine, Serial;

const
  Exit* = 0; Write* = 1; Now* = 2;   (* номера вызовов *)
  Self* = 3; Exchange* = 4; Signal* = 5; SignalAll* = 6; Sleep* = 7; Quiet* = 8;
  Save* = 9; Load* = 10;
  Bad = -1;                          (* результат: вызов неверен *)

(*@ purpose: Вывести n байтов процесса с адреса a в COM1 (fd = 1) или COM2 (fd = 2); результат
      -- n или Bad.
    modifies: io
    example: Put(1, адрес "hi", 2) = 2
*)
procedure Put(fd, a, n: longint): longint;
  var result, i: longint; port: integer;
begin
  result := Bad;
  if ((fd = 1) or (fd = 2)) & KUser.Span(a, n) then
    if fd = 1 then port := Serial.Com1 else port := Serial.Com2 end;
    for i := 0 to n - 1 do Serial.Put(port, chr(short(Machine.Get8(a + i)))) end;
    result := n
  end;
  return result
end Put;

(*@ purpose: Начало (a = 0) или конец (a = 1) обменной кучи; иначе -- Bad.
    modifies: -
    example: Region(0) -- начало
*)
procedure Region(a: longint): longint;
  var result, lo, hi: longint;
begin
  KMem.Exchange(lo, hi); result := Bad;
  if a = 0 then result := lo elsif a = 1 then result := hi end;
  return result
end Region;

(*@ purpose: Save (save) или Load (~save) хранилища KStore: ключ -- b байтов с адреса a, данные
      -- с адреса c, их длина (наибольшая -- для Load) -- d; результат -- 0 или длина данных
      Load, Bad -- адреса неверны или не вышло.
    modifies: память процесса, io, диск
    example: Keep(true, адрес "/svc/Store", 10, адрес, 64) = 0
*)
procedure Keep(save: boolean; a, b, c, d: longint): longint;
  var result: longint;
begin
  result := Bad;
  if (b > 0) & (b <= KStore.Key) & (d >= 0) & (d <= KStore.Max) & KUser.Span(a, b)
      & KUser.Span(c, d) then
    Machine.Sti;
    if ~save then result := KStore.Load(a, short(b), c, d)
    elsif KStore.Save(a, short(b), c, d) then result := 0
    end;
    Machine.Cli
  end;
  return result
end Keep;

(*@ purpose: Номер процесса из аргумента a (вне таблицы -- -1).
    post 60: (result >= -1) & (result < KProc.Max)
    modifies: -
    example: Proc(1) = 1
*)
procedure Proc(a: longint): integer;
  var result: integer;
begin
  result := -1;
  if (a >= 0) & (a < KProc.Max) then result := short(a) end;
  assert((result >= -1) & (result < KProc.Max), 60);
  return result
end Proc;

(*@ purpose: okc_syscall: системный вызов n с аргументами a, b, c, d текущего процесса.
    symbol: okc_syscall
    modifies: процессы, io
    example: Machine.Syscall(1, 1, адрес, 5, 0) в процессе -- Call(1, 1, адрес, 5, 0)
*)
procedure Call(n, a, b, c, d: longint): longint;
  var result: longint;
begin
  result := Bad;
  if KUser.Current() = KUser.None then
  elsif n = Exit then KUser.Exit(short(a))
  elsif n = Write then result := Put(a, b, c)
  elsif n = Now then result := KTimer.Now()
  elsif n = Self then result := KUser.Current()
  elsif n = Exchange then result := Region(a)
  elsif n = Signal then KProc.Signal(Proc(a)); result := 0
  elsif n = SignalAll then KProc.SignalAll(Proc(a)); result := 0
  elsif n = Sleep then result := KProc.Sleep(KUser.Current(), a, b # 0)
  elsif (n = Quiet) & KUser.Inside(a, 8) then KProc.Quiet(KUser.Current(), a); result := 0
  elsif (n = Save) or (n = Load) then result := Keep(n = Save, a, b, c, d)
  end;
  return result
end Call;

(*@ purpose: Обработчик тика таймера (KTimer.Hook): если прерван процесс в кольце 3 (кадр
      frame: адрес команды, затем cs) -- KProc.Tick.
    pre 20: frame # 0
    modifies: задачи, процессы, CR3, TSS
    example: KTimer.Tick вызывает Tick(0, кадр)
*)
procedure Tick(i: integer; frame: longint);
begin
  assert(frame # 0, 20);
  if (KUser.Current() # KUser.None) & (Machine.Get64(frame + 8) mod 4 = 3) then
    KProc.Tick(KUser.Current())
  end
end Tick;

begin
  KTimer.Hook(Machine.ProcAdr(Tick))
end KSys.
