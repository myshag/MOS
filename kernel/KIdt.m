(*@ module: KIdt
    kind: system
    purpose: Таблица прерываний IDT: шлюзы прерываний по номерам векторов (Set) и обработчики
      исключений процессора 0..21: исключение процесса разбирает KUser.Fault (страница по
      требованию или конец процесса), исключение ядра -- ловушка с сообщением (KTrap.Fault,
      docs/KERNEL.md).
    note: Шлюз -- 16 байтов: адрес входа, селектор кода KCpu.Code, номер стека IST, тип 8Eh
      (шлюз прерывания: на входе прерывания запрещены). Двойная ошибка идёт на стек
      KCpu.Double, отказ страницы -- на KCpu.Paging: так сообщается и о переполнении стека.
      Векторы без шлюза (9, 15, 22..31 и свободные) дают ошибку "нет сегмента".
*)
module KIdt;

import KCpu, KTrap, KUser, Machine;

const
  Vectors* = 256;       (* число векторов *)
  Gate = 8EH;           (* шлюз прерывания, есть, уровень 0 *)

var
  idt: array Vectors * 2 of longint;
  idtr: array 2 of longint;     (* предел (2 байта) и адрес (8 байтов) *)

(*@ purpose: Поставить на вектор vector шлюз со входом entry (Machine.ProcAdr обработчика) и
      стеком IST номер ist (0 -- текущий стек).
    pre 20: (vector >= 0) & (vector < Vectors)
    pre 21: (entry > 0) & (entry < 40000000H) & (ist >= 0) & (ist <= 7)
    modifies: idt
    example: Set(32, Machine.ProcAdr(Tick), 0)
*)
procedure Set*(vector: integer; entry: longint; ist: integer);
begin
  assert((vector >= 0) & (vector < Vectors), 20);
  assert((entry > 0) & (entry < 40000000H) & (ist >= 0) & (ist <= 7), 21);
  idt[vector * 2] := entry mod 10000H + KCpu.Code * 10000H + ist * 100000000H
    + Gate * 10000000000H + entry div 10000H * 1000000000000H;
  idt[vector * 2 + 1] := 0
end Set;

(*@ purpose: Исключение vector с кадром frame и кодом ошибки code: процесса -- KUser.Fault,
      иначе (или если KUser вернул ложь) -- ловушка ядра KTrap.Fault.
    modifies: страницы, процессы, io
    example: Fail(14, frame, code) в PageFault
*)
procedure Fail(vector: integer; frame, code: longint);
begin
  if ~KUser.Fault(vector, frame, code) then KTrap.Fault(vector, frame, code) end
end Fail;

(*@ purpose: Исключение 0: деление на нуль (#DE).
    interrupt: вектор 0
    modifies: io
*)
procedure DivideError(frame: longint);
begin
  Fail(0, frame, 0)
end DivideError;

(*@ purpose: Исключение 1: отладка (#DB).
    interrupt: вектор 1
    modifies: io
*)
procedure Debug(frame: longint);
begin
  Fail(1, frame, 0)
end Debug;

(*@ purpose: Исключение 2: немаскируемое прерывание (NMI).
    interrupt: вектор 2
    modifies: io
*)
procedure Nmi(frame: longint);
begin
  Fail(2, frame, 0)
end Nmi;

(*@ purpose: Исключение 3: точка останова (#BP).
    interrupt: вектор 3
    modifies: io
*)
procedure Breakpoint(frame: longint);
begin
  Fail(3, frame, 0)
end Breakpoint;

(*@ purpose: Исключение 4: переполнение INTO (#OF).
    interrupt: вектор 4
    modifies: io
*)
procedure Overflow(frame: longint);
begin
  Fail(4, frame, 0)
end Overflow;

(*@ purpose: Исключение 5: выход за границы BOUND (#BR).
    interrupt: вектор 5
    modifies: io
*)
procedure Bound(frame: longint);
begin
  Fail(5, frame, 0)
end Bound;

(*@ purpose: Исключение 6: недопустимая команда (#UD).
    interrupt: вектор 6
    modifies: io
*)
procedure InvalidOpcode(frame: longint);
begin
  Fail(6, frame, 0)
end InvalidOpcode;

(*@ purpose: Исключение 7: нет сопроцессора (#NM).
    interrupt: вектор 7
    modifies: io
*)
procedure NoDevice(frame: longint);
begin
  Fail(7, frame, 0)
end NoDevice;

(*@ purpose: Исключение 8: двойная ошибка (#DF).
    interrupt: вектор 8
    modifies: io
*)
procedure DoubleFault(frame, code: longint);
begin
  Fail(8, frame, code)
end DoubleFault;

(*@ purpose: Исключение 10: неверный TSS (#TS).
    interrupt: вектор 10
    modifies: io
*)
procedure InvalidTss(frame, code: longint);
begin
  Fail(10, frame, code)
end InvalidTss;

(*@ purpose: Исключение 11: нет сегмента (#NP).
    interrupt: вектор 11
    modifies: io
*)
procedure NoSegment(frame, code: longint);
begin
  Fail(11, frame, code)
end NoSegment;

(*@ purpose: Исключение 12: ошибка сегмента стека (#SS).
    interrupt: вектор 12
    modifies: io
*)
procedure StackFault(frame, code: longint);
begin
  Fail(12, frame, code)
end StackFault;

(*@ purpose: Исключение 13: общая ошибка защиты (#GP).
    interrupt: вектор 13
    modifies: io
*)
procedure Protection(frame, code: longint);
begin
  Fail(13, frame, code)
end Protection;

(*@ purpose: Исключение 14: отказ страницы (#PF).
    interrupt: вектор 14
    modifies: io
*)
procedure PageFault(frame, code: longint);
begin
  Fail(14, frame, code)
end PageFault;

(*@ purpose: Исключение 16: ошибка x87 (#MF).
    interrupt: вектор 16
    modifies: io
*)
procedure X87(frame: longint);
begin
  Fail(16, frame, 0)
end X87;

(*@ purpose: Исключение 17: невыровненный доступ (#AC).
    interrupt: вектор 17
    modifies: io
*)
procedure Alignment(frame, code: longint);
begin
  Fail(17, frame, code)
end Alignment;

(*@ purpose: Исключение 18: ошибка машины (#MC).
    interrupt: вектор 18
    modifies: io
*)
procedure MachineCheck(frame: longint);
begin
  Fail(18, frame, 0)
end MachineCheck;

(*@ purpose: Исключение 19: ошибка SIMD (#XM).
    interrupt: вектор 19
    modifies: io
*)
procedure Simd(frame: longint);
begin
  Fail(19, frame, 0)
end Simd;

(*@ purpose: Исключение 20: виртуализация (#VE).
    interrupt: вектор 20
    modifies: io
*)
procedure Virtualization(frame: longint);
begin
  Fail(20, frame, 0)
end Virtualization;

(*@ purpose: Исключение 21: защита потока управления (#CP).
    interrupt: вектор 21
    modifies: io
*)
procedure ControlProtection(frame, code: longint);
begin
  Fail(21, frame, code)
end ControlProtection;

(*@ purpose: Поставить шлюзы исключений процессора и загрузить IDT.
    modifies: idt, idtr, io
    example: Setup в теле модуля
*)
procedure Setup;
begin
  Set(0, Machine.ProcAdr(DivideError), 0);
  Set(1, Machine.ProcAdr(Debug), 0);
  Set(2, Machine.ProcAdr(Nmi), 0);
  Set(3, Machine.ProcAdr(Breakpoint), 0);
  Set(4, Machine.ProcAdr(Overflow), 0);
  Set(5, Machine.ProcAdr(Bound), 0);
  Set(6, Machine.ProcAdr(InvalidOpcode), 0);
  Set(7, Machine.ProcAdr(NoDevice), 0);
  Set(8, Machine.ProcAdr(DoubleFault), KCpu.Double);
  Set(10, Machine.ProcAdr(InvalidTss), 0);
  Set(11, Machine.ProcAdr(NoSegment), 0);
  Set(12, Machine.ProcAdr(StackFault), 0);
  Set(13, Machine.ProcAdr(Protection), 0);
  Set(14, Machine.ProcAdr(PageFault), KCpu.Paging);
  Set(16, Machine.ProcAdr(X87), 0);
  Set(17, Machine.ProcAdr(Alignment), 0);
  Set(18, Machine.ProcAdr(MachineCheck), 0);
  Set(19, Machine.ProcAdr(Simd), 0);
  Set(20, Machine.ProcAdr(Virtualization), 0);
  Set(21, Machine.ProcAdr(ControlProtection), 0);
  Machine.Put16(Machine.Adr(idtr), len(idt) * 8 - 1);
  Machine.Put64(Machine.Adr(idtr) + 2, Machine.Adr(idt));
  Machine.Lidt(Machine.Adr(idtr))
end Setup;

begin
  Setup
end KIdt.
