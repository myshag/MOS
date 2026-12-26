(*@ module: KStore
    kind: system
    purpose: Хранилище состояния сервисов на диске virtio (docs/KERNEL.md, раздел 16; V-11):
      запись -- байты под ключом (путём имени сервиса); Save пишет, Load читает. Его зовут
      системные вызовы Save и Load (KSys): сервер сервиса восстанавливает переменные
      программы при старте и сохраняет их в конце (KSvc), как файл состояния у rt/okcproc.c.
    note: Сектор 0 -- каталог: слово Magic, затем Slots записей по Entry байтов [длина ключа
      (0 -- запись свободна), длина данных, ключ]; данные записи k -- Span секторов с сектора
      1 + k * Span. Диска нет, он меньше хранилища или чужой (нет Magic) -- каталог пуст;
      пишется он только при Save. Адреса ключа и данных -- в текущем адресном пространстве
      (в системном вызове -- процесса, их проверяет KSys); байты идут через буферы модуля,
      потому что диск пишет и читает физическую память (у ядра она совпадает с адресами).
      Запрос к диску ждёт прерывания в hlt: вызывающий разрешает прерывания.
*)
module KStore;

import KBlk, Machine;

const
  Magic = 45524F5453534F4DH;   (* "MOSSTORE" *)
  Slots* = 7;                  (* записей *)
  Entry = 64;                  (* байтов записи каталога *)
  Key* = 48;                   (* наибольшая длина ключа *)
  Span = 256;                  (* секторов данных записи *)
  Max* = Span * KBlk.Sector;   (* наибольшая длина данных: 128 КиБ *)

var
  dir, data: array KBlk.Sector of char;   (* каталог; сектор данных *)

(*@ purpose: Прочитать каталог в dir; ложь -- диска нет или он меньше хранилища. Чужой диск
      -- пустой каталог.
    modifies: dir, io
    example: if Directory() then ... end
*)
procedure Directory(): boolean;
  var result: boolean; i: integer;
begin
  result := KBlk.Present();
  if result then result := KBlk.Size() >= 1 + Slots * Span end;
  if result then result := KBlk.Read(0, dir) end;
  if result & (Machine.Get64(Machine.Adr(dir)) # Magic) then
    for i := 0 to KBlk.Sector - 1 do dir[i] := 0X end;
    Machine.Put64(Machine.Adr(dir), Magic)
  end;
  return result
end Directory;

(*@ purpose: Адрес записи k каталога dir.
    pre 20: (k >= 0) & (k < Slots)
    modifies: -
    example: Machine.Get64(Slot(0)) -- длина ключа первой записи
*)
procedure Slot(k: integer): longint;
  var result: longint;
begin
  assert((k >= 0) & (k < Slots), 20);
  result := Machine.Adr(dir) + Entry * (k + 1);
  return result
end Slot;

(*@ purpose: Запись каталога с ключом из n байтов по адресу key; -1 -- нет.
    pre 20: (n > 0) & (n <= Key)
    post 60: (result >= -1) & (result < Slots)
    modifies: -
    example: Find(адрес "/svc/Store", 10)
*)
procedure Find(key: longint; n: integer): integer;
  var result, k, i: integer; same: boolean;
begin
  assert((n > 0) & (n <= Key), 20);
  result := -1;
  for k := Slots - 1 to 0 by -1 do
    same := Machine.Get64(Slot(k)) = n; i := 0;
    (*@ invariant -: байты ключа до i совпали
        variant: n - i
    *)
    while same & (i < n) do
      same := Machine.Get8(Slot(k) + 16 + i) = Machine.Get8(key + i); inc(i)
    end;
    if same then result := k end
  end;
  assert((result >= -1) & (result < Slots), 60);
  return result
end Find;

(*@ purpose: Записать данные длины bytes с адреса src в данные записи k; ложь -- ошибка диска.
    pre 20: (k >= 0) & (k < Slots) & (bytes >= 0) & (bytes <= Max)
    modifies: data, io, диск
    example: Put(0, адрес, 100)
*)
procedure Put(k: integer; src, bytes: longint): boolean;
  var result: boolean; off, n: longint;
begin
  assert((k >= 0) & (k < Slots) & (bytes >= 0) & (bytes <= Max), 20);
  result := true; off := 0;
  (*@ invariant -: байты [0, off) записаны
      variant: bytes - off
  *)
  while result & (off < bytes) do
    n := bytes - off;
    if n > KBlk.Sector then n := KBlk.Sector end;
    Machine.Copy(src + off, Machine.Adr(data), n);
    result := KBlk.Write(1 + k * Span + off div KBlk.Sector, data); off := off + n
  end;
  return result
end Put;

(*@ purpose: Прочитать данные длины bytes записи k по адресу dst; ложь -- ошибка диска.
    pre 20: (k >= 0) & (k < Slots) & (bytes >= 0) & (bytes <= Max)
    modifies: data, память по dst, io
    example: Get(0, адрес, 100)
*)
procedure Get(k: integer; dst, bytes: longint): boolean;
  var result: boolean; off, n: longint;
begin
  assert((k >= 0) & (k < Slots) & (bytes >= 0) & (bytes <= Max), 20);
  result := true; off := 0;
  (*@ invariant -: байты [0, off) прочитаны
      variant: bytes - off
  *)
  while result & (off < bytes) do
    n := bytes - off;
    if n > KBlk.Sector then n := KBlk.Sector end;
    result := KBlk.Read(1 + k * Span + off div KBlk.Sector, data);
    Machine.Copy(Machine.Adr(data), dst + off, n); off := off + n
  end;
  return result
end Get;

(*@ purpose: Записать данные длины bytes с адреса src под ключом из n байтов по адресу key: в его
      запись или в свободную; ложь -- нет диска, места или ошибка диска. Каталог пишется
      после данных.
    pre 20: (n > 0) & (n <= Key) & (bytes >= 0) & (bytes <= Max)
    modifies: dir, data, io, диск
    example: Save(адрес "/svc/Store", 10, адрес состояния, 64)
*)
procedure Save*(key: longint; n: integer; src, bytes: longint): boolean;
  var result: boolean; k: integer;
begin
  assert((n > 0) & (n <= Key) & (bytes >= 0) & (bytes <= Max), 20);
  result := Directory(); k := -1;
  if result then
    k := Find(key, n);
    if k < 0 then
      k := 0;
      (*@ invariant -: записи до k заняты
          variant: Slots - k
      *)
      while (k < Slots) & (Machine.Get64(Slot(k)) # 0) do inc(k) end;
      if k = Slots then k := -1 end
    end
  end;
  result := result & (k >= 0);
  if result then result := Put(k, src, bytes) end;
  if result then
    Machine.Put64(Slot(k), n); Machine.Put64(Slot(k) + 8, bytes);
    Machine.Copy(key, Slot(k) + 16, n);
    result := KBlk.Write(0, dir)
  end;
  return result
end Save;

(*@ purpose: Прочитать по адресу dst данные под ключом из n байтов по адресу key, если их не
      больше room байтов; результат -- их длина, -1 -- нет диска, записи, места или ошибка.
    pre 20: (n > 0) & (n <= Key) & (room >= 0)
    post 60: (result >= -1) & (result <= room)
    modifies: dir, data, память по dst, io
    example: Load(адрес "/svc/Store", 10, адрес, 64) = 64 после Save того же
*)
procedure Load*(key: longint; n: integer; dst, room: longint): longint;
  var result: longint; k: integer;
begin
  assert((n > 0) & (n <= Key) & (room >= 0), 20);
  result := -1;
  if Directory() then
    k := Find(key, n);
    if k >= 0 then
      result := Machine.Get64(Slot(k) + 8);
      if (result < 0) or (result > room) or (result > Max) or ~Get(k, dst, result) then
        result := -1
      end
    end
  end;
  assert((result >= -1) & (result <= room), 60);
  return result
end Load;

end KStore.
