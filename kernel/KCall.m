(*@ module: KCall
    kind: system
    purpose: Системные вызовы хранилища и устройств (docs/KERNEL.md, разделы 16 и 18; их
      номера разбирает KSys): Save (9) и Load (10) -- состояние сервиса на диске под ключом a
      длины b, данные -- c, длина (наибольшая длина) -- d (KStore: результат Save -- 0, Load --
      длина данных); Device (11) -- сведение a об устройстве номер b процесса (0 -- первый
      порт, 1 -- число портов, 2 -- линия прерывания, 3 -- число устройств процесса), Pending
      (12) -- прерываний устройства номер a с прошлого вопроса, Unmask (13) -- устройству a
      снова можно просить прерывания (KDev). Неверный вызов -- результат -1.
    note: Ключ Save и Load -- внутри пространства процесса (KUser.Span), данные -- там же или
      в обменной области (Shared: в ней сервер собирает запись, KSvc.Keep); на время Save и
      Load прерывания разрешены (диск будит hlt). Диск, отданный процессу-драйверу (KDev),
      хранилище не трогает: Save и Load тогда -- -1.
*)
module KCall;

import KBlk, KDev, KMem, KStore, KUser, Machine;

const
  Save* = 9; Load* = 10; Device* = 11; Pending* = 12; Unmask* = 13;   (* номера вызовов *)
  Bad = -1;                          (* результат: вызов неверен *)

(*@ purpose: n байтов с адреса a лежат в обменной области (KMem.Exchange). Она отображена в
      каждый процесс по тому же адресу, что и в ядре, и открыта ему на запись, поэтому буфер
      Save и Load в ней не даёт процессу ничего сверх того, что у него уже есть.
    modifies: -
    example: Shared(блок KXMem.New(80, KXMem.Name, 2), 80)
*)
procedure Shared(a, n: longint): boolean;
  var result: boolean; lo, hi: longint;
begin
  KMem.Exchange(lo, hi);
  result := (n >= 0) & (a >= lo) & (a <= hi - n);
  return result
end Shared;

(*@ purpose: Save (save) или Load (~save) хранилища KStore: ключ -- b байтов с адреса a, данные
      -- с адреса c (в пространстве процесса или в обменной области), их длина (наибольшая --
      для Load) -- d; результат -- 0 или длина данных Load, Bad -- адреса неверны, диск у
      драйвера или не вышло.
    modifies: память процесса, io, диск
    example: Keep(true, адрес "/svc/Store", 10, адрес, 64) = 0
*)
procedure Keep(save: boolean; a, b, c, d: longint): longint;
  var result: longint;
begin
  result := Bad;
  if (b > 0) & (b <= KStore.Key) & (d >= 0) & (d <= KStore.Max) & KUser.Span(a, b)
      & (KUser.Span(c, d) or Shared(c, d)) & ~KDev.Owned(KBlk.Vendor, KBlk.Id) then
    Machine.Sti;
    if ~save then result := KStore.Load(a, short(b), c, d)
    elsif KStore.Save(a, short(b), c, d) then result := 0
    end;
    Machine.Cli
  end;
  return result
end Keep;

(*@ purpose: Системный вызов n (Save .. Unmask) с аргументами a, b, c, d процесса p.
    pre 20: (p >= 0) & (n >= Save) & (n <= Unmask)
    modifies: память процесса, устройства, io, диск
    example: Call(p, Pending, 0, 0, 0, 0) = 1
*)
procedure Call*(p: integer; n, a, b, c, d: longint): longint;
  var result: longint;
begin
  assert((p >= 0) & (n >= Save) & (n <= Unmask), 20);
  result := Bad;
  if (n = Save) or (n = Load) then result := Keep(n = Save, a, b, c, d)
  elsif n = Device then result := KDev.Info(p, b, a)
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
