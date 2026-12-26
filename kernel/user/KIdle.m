(*@ module: KIdle
    kind: system
    purpose: Все задачи процесса ждут (docs/KERNEL.md, раздел 12): процесс сбрасывает вывод и
      спит в ядре (системный вызов Sleep, KProc.Sleep), пока его не разбудит другой процесс
      или ядро; ядро говорит и о взаимной блокировке процессов (K-19), и о том, что сервису,
      ждущему клиентов, пора кончиться (ждут все процессы, раздел 14).
      Ядро вытесняет процесс по таймеру (docs/KERNEL.md, раздел 15), но не внутри участка,
      который меняет обменную область (Enter -- Leave): там общие блоки на миг несогласованы.
    note: seen -- последнее значение счётчика пробуждений: пробуждение, пришедшее, пока
      процесс работал, не теряется -- Sleep тогда сразу возвращается. depth -- вложенность
      участков; его адрес процесс сообщает ядру (Begin, системный вызов Quiet), и ядро читает
      его в прерывании таймера, поэтому depth читается и пишется volatile (Machine.Get64,
      Put64) -- в том же порядке, что и обменная область. В ожидании (KTask.Block) участок
      прерывается (Hush): там блоки согласованы, а другие задачи процесса работают.
      Процесс-драйвер, ждущий прерывания устройства (Device, Dev.Wait), спит в режиме
      устройства: ядро не считает его сон взаимной блокировкой (docs/KERNEL.md, раздел 18).
*)
module KIdle;

import Machine, Serial;

const
  Sleep = 7; Quiet = 8;     (* KSys.Sleep, KSys.Quiet *)
  Keep = 9; Fetch = 10;     (* KCall.Save, KCall.Load *)
  Doomed = -1; Stop = -2;   (* ответы Sleep: взаимная блокировка, сервису пора кончиться *)
  Serve = 1; Wire = 2;      (* режимы сна: KProc.Serving, KProc.Device *)

var
  seen: longint;      (* счётчик пробуждений, который процесс уже видел *)
  serving: boolean;   (* сервис ждёт клиентов *)
  stopped: boolean;   (* сервису пора кончиться *)
  depth: longint;     (* вложенность участков обменной области *)
  devices: integer;   (* задач, ждущих прерывания устройства *)

(*@ purpose: Спать до пробуждения: истина -- разбудили (задачам проверить условия снова),
      ложь -- взаимная блокировка.
    modifies: seen, stopped, io
    example: if ~Idle() then ловушка deadlock end
*)
procedure Idle*(): boolean;
  var result: boolean; r, s: longint;
begin
  Serial.Flush;
  s := 0;
  if devices > 0 then s := Wire elsif serving then s := Serve end;
  r := Machine.Syscall(Sleep, seen, s, 0, 0); result := r # Doomed;
  if r = Stop then stopped := true elsif r >= 0 then seen := r end;
  return result
end Idle;

(*@ purpose: Другие процессы есть (их запускает пускач): клиенты могут прийти позже.
    post 60: ~result
    modifies: -
    example: Alone() = ложь
*)
procedure Alone*(): boolean;
  var result: boolean;
begin
  result := false;
  assert(~result, 60);
  return result
end Alone;

(*@ purpose: Сервис ждёт клиентов (b) или выполняет запрос (~b): ядро различает простой
      сервисов и взаимную блокировку.
    modifies: serving
    example: Serving(true) перед ожиданием в KSvc
*)
procedure Serving*(b: boolean);
begin
  serving := b
end Serving;

(*@ purpose: Задач, ждущих прерывания устройства, стало больше на d (Dev.Wait: 1 перед
      ожиданием, -1 после): пока они есть, процесс спит в режиме устройства.
    pre 20: devices + d >= 0
    modifies: devices
    example: Device(1); ждать; Device(-1)
*)
procedure Device*(d: integer);
begin
  assert(devices + d >= 0, 20);
  devices := devices + d
end Device;

(*@ purpose: Ждут все процессы, и сервису пора кончиться.
    modifies: -
    example: while ~Stopped() do ... end
*)
procedure Stopped*(): boolean;
  var result: boolean;
begin
  result := stopped;
  return result
end Stopped;

(*@ purpose: Сообщить ядру адрес depth: внутри участков ядро процесс не вытесняет.
    modifies: io
    example: Begin в UStart перед телами модулей
*)
procedure Begin*;
  var r: longint;
begin
  Machine.Put64(Machine.Adr(depth), 0);
  r := Machine.Syscall(Quiet, Machine.Adr(depth), 0, 0, 0)
end Begin;

(*@ purpose: Начало участка, который меняет обменную область: вложенность + 1.
    modifies: depth
    example: Enter в начале KChan.Send
*)
procedure Enter*;
begin
  Machine.Put64(Machine.Adr(depth), Machine.Get64(Machine.Adr(depth)) + 1)
end Enter;

(*@ purpose: Конец участка обменной области: вложенность - 1.
    modifies: depth
    example: Leave в конце KChan.Send
*)
procedure Leave*;
begin
  Machine.Put64(Machine.Adr(depth), Machine.Get64(Machine.Adr(depth)) - 1)
end Leave;

(*@ purpose: Вложенность участков стала d; результат -- прежняя.
    pre 20: d >= 0
    post 60: result >= 0
    modifies: depth
    example: d := Hush(0) перед ожиданием в KTask.Block, Hush(d) -- после
*)
procedure Hush*(d: integer): integer;
  var result: integer;
begin
  assert(d >= 0, 20);
  result := short(Machine.Get64(Machine.Adr(depth)));
  Machine.Put64(Machine.Adr(depth), d);
  assert(result >= 0, 60);
  return result
end Hush;

(*@ purpose: Сохранить данные длины bytes с адреса src под ключом из n байтов по адресу key в
      хранилище на диске (системный вызов Save, KStore); ложь -- не вышло.
    modifies: io, диск
    example: Save(путь, 10, адрес, 64)
*)
procedure Save*(key: longint; n: integer; src, bytes: longint): boolean;
  var result: boolean;
begin
  result := Machine.Syscall(Keep, key, n, src, bytes) = 0;
  return result
end Save;

(*@ purpose: Прочитать по адресу dst данные под ключом из n байтов по адресу key, если их не
      больше room байтов (системный вызов Load); результат -- их длина, -1 -- не вышло.
    modifies: память по dst, io
    example: Load(путь, 10, адрес, 64) = 64 после Save того же
*)
procedure Load*(key: longint; n: integer; dst, room: longint): longint;
  var result: longint;
begin
  result := Machine.Syscall(Fetch, key, n, dst, room);
  return result
end Load;

end KIdle.
