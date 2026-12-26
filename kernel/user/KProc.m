(*@ module: KProc
    kind: system
    purpose: Процесс для обменной кучи (docs/KERNEL.md, раздел 12): свой номер (Me) и
      пробуждение других процессов -- системные вызовы Self, Signal, SignalAll; в ядре тот
      же интерфейс даёт kernel/KProc.m.
*)
module KProc;

import Machine;

const
  Self = 3; Wake = 5; WakeAll = 6;   (* KSys.Self, KSys.Signal, KSys.SignalAll *)

var
  me: integer;        (* номер процесса *)
  known: boolean;     (* me получен *)

(*@ purpose: Номер этого процесса.
    post 60: result >= 0
    modifies: me, known
    example: Me() = 0 у первого процесса пускача
*)
procedure Me*(): integer;
  var result: integer;
begin
  if ~known then me := short(Machine.Syscall(Self, 0, 0, 0, 0)); known := true end;
  result := me;
  assert(result >= 0, 60);
  return result
end Me;

(*@ purpose: Разбудить процесс p (его задача ждёт на конце канала или имени).
    modifies: io
    example: Signal(1)
*)
procedure Signal*(p: integer);
  var r: longint;
begin
  r := Machine.Syscall(Wake, p, 0, 0, 0)
end Signal;

(*@ purpose: Разбудить все процессы, кроме except.
    modifies: io
    example: SignalAll(Me()) -- место в очереди имени освободилось
*)
procedure SignalAll*(except: integer);
  var r: longint;
begin
  r := Machine.Syscall(WakeAll, except, 0, 0, 0)
end SignalAll;

end KProc.
