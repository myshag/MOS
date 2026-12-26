(*@ module: KProc
    kind: system
    purpose: Процессы для проверки обменной кучи ядра на Linux (docs/KERNEL.md, раздел 12):
      один процесс ОС, но проверка может действовать от имени разных процессов (Act) --
      так XProcTest проверяет владельцев и уборку за кончившимся процессом (K-4). Пробуждения
      чужих процессов только считаются (Signals).
*)
module KProc;

var
  me: integer;        (* от имени какого процесса действует код (-1 -- ядро) *)
  signals: integer;   (* пробуждений чужих процессов *)
  acting: boolean;    (* me задан *)

(*@ purpose: Номер процесса, от имени которого действует код (-1 -- ядро, по умолчанию).
    post 60: result >= -1
    modifies: -
    example: Me() = -1
*)
procedure Me*(): integer;
  var result: integer;
begin
  result := -1;
  if acting then result := me end;
  assert(result >= -1, 60);
  return result
end Me;

(*@ purpose: Действовать дальше от имени процесса p (-1 -- ядро).
    pre 20: p >= -1
    modifies: me, acting
    example: Act(0)
*)
procedure Act*(p: integer);
begin
  assert(p >= -1, 20);
  me := p; acting := true
end Act;

(*@ purpose: Разбудить процесс p -- только посчитать.
    modifies: signals
    example: Signal(1)
*)
procedure Signal*(p: integer);
begin
  inc(signals)
end Signal;

(*@ purpose: Разбудить все процессы, кроме except, -- только посчитать.
    modifies: signals
    example: SignalAll(-1)
*)
procedure SignalAll*(except: integer);
begin
  inc(signals)
end SignalAll;

(*@ purpose: Сколько раз будили чужие процессы.
    post 60: result >= 0
    modifies: -
    example: Signals() = 0 в одном процессе
*)
procedure Signals*(): integer;
  var result: integer;
begin
  result := signals;
  assert(result >= 0, 60);
  return result
end Signals;

end KProc.
