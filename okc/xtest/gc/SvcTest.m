(*@ module: SvcTest
    kind: system
    purpose: Сервисы ядра (kernel/KSvc.m) на Linux: сервер и клиент -- задачи одного процесса,
      описатель сервиса с одной процедурой (удвоить число) собран вручную. Клиент вызывает
      процедуру, недоступный сервис даёт 0, сервер кончается, когда клиентов и задач нет, и
      принимает имя снова. Нарушенное предусловие (KTrap.Fire, V-6) закрывает разговор, и
      ловушка -- у клиента с местом нарушения.
    note: Описатель, таблица переходов, раскладка и строки -- в переменных модуля (адреса --
      Machine.Adr).
*)
module SvcTest;

import KSvc, KTrap, KXHeap, Machine, Out;

var
  desc, gone: array 20 of integer;   (* описатели сервисов: обслуживаемый и без сервера *)
  table: array 4 of integer;         (* переходы: запрос 0 -- состояние 1, ответ 1 -- 0 *)
  lay: array 5 of integer;           (* раскладка запроса: 8 байт без указателей *)
  path, nobody, store: array 4 of integer;   (* строки "/svc/T", "/svc/U", "Store" *)

(*@ purpose: Записать строку s с 0X по адресу a.
    pre 20: a # 0
    modifies: память по адресу a
    example: Text(Machine.Adr(path[0]), "/svc/T")
*)
procedure Text(a: longint; s: array of char);
  var k: integer;
begin
  assert(a # 0, 20);
  k := 0;
  (*@ invariant -: знаки s до k записаны
      variant: len(s) - k
  *)
  while (k < len(s)) & (s[k] # 0X) do Machine.Put8(a + k, ord(s[k])); inc(k) end;
  Machine.Put8(a + k, 0)
end Text;

(*@ purpose: Выполнить запрос i над блоком p: удвоить число; отрицательное -- нарушенное
      предусловие 21 в строке 58 модуля Store.
    modifies: блок p, io
    example: Dispatch(0, блок с 7) -- в блоке 14
*)
procedure Dispatch(i: integer; p: longint);
begin
  if Machine.Get32(p) >= 80000000H then KTrap.Fire(21, Machine.Adr(store[0]), 58) end;
  Machine.Put32(p, 2 * Machine.Get32(p) + i)
end Dispatch;

(*@ purpose: Описатель сервиса по адресу d с именем по адресу s.
    pre 20: (d # 0) & (s # 0)
    modifies: память по адресу d
    example: Describe(Machine.Adr(desc[0]), Machine.Adr(path[0]))
*)
procedure Describe(d, s: longint);
begin
  assert((d # 0) & (s # 0), 20);
  Machine.Fill(d, 72, 0);
  Machine.Put32(d, 2); Machine.Put32(d + 4, 2); Machine.Put64(d + 8, Machine.Adr(table[0]));
  Machine.Put64(d + 16, 777); Machine.Put64(d + 24, s); Machine.Put32(d + 32, 1);
  Machine.Put64(d + 40, Machine.ProcAdr(Dispatch))
end Describe;

(*@ purpose: Вызвать сервис d с числом v и напечатать ответ.
    pre 20: d # 0
    modifies: соединение d, io
    example: Ask(d, 7) печатает call 7: 14
*)
procedure Ask(d: longint; v: integer);
  var m, r: longint;
begin
  assert(d # 0, 20);
  m := KXHeap.New(8, Machine.Adr(lay[0])); Machine.Put32(m, v);
  r := KSvc.Call(d, 0, m, 0, 0);
  Out.String("call "); Out.Int(v, 0); Out.String(": ");
  if r = 0 then Out.String("unavailable") else Out.Int(short(Machine.Get32(r)), 0) end;
  Out.Ln;
  if r # 0 then KXHeap.Dispose(r) end
end Ask;

(*@ purpose: Первый клиент: два вызова, недоступный сервис; уходя, закрыть соединение.
    modifies: соединение desc, io
*)
procedure Client;
  var d: longint;
begin
  d := Machine.Adr(desc[0]);
  Ask(d, 7); Ask(d, 50); Ask(Machine.Adr(gone[0]), 1);
  KXHeap.Close(Machine.Get64(d + 48)); Machine.Put64(d + 48, 0)
end Client;

(*@ purpose: Второй клиент: вызов, затем нарушенное предусловие.
    modifies: соединение desc, io
*)
procedure Breaker;
begin
  Ask(Machine.Adr(desc[0]), 3); Ask(Machine.Adr(desc[0]), -1)
end Breaker;

begin
  table[0] := 2; table[3] := 1; lay[1] := 8;
  Text(Machine.Adr(path[0]), "/svc/T"); Text(Machine.Adr(nobody[0]), "/svc/U");
  Text(Machine.Adr(store[0]), "Store");
  Describe(Machine.Adr(desc[0]), Machine.Adr(path[0]));
  Describe(Machine.Adr(gone[0]), Machine.Adr(nobody[0]));
  spawn Client();
  KSvc.Serve(Machine.Adr(desc[0]));
  Out.String("served, live "); Out.Int(short(KXHeap.Live()), 0); Out.Ln;
  spawn Breaker();
  KSvc.Serve(Machine.Adr(desc[0]));
  Out.String("not reached"); Out.Ln
end SvcTest.
