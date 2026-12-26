(*@ module: KPic
    kind: system
    purpose: Контроллер прерываний 8259 (два, ведущий и ведомый): линии IRQ 0..15 -- на
      векторы 32..47, разрешение линии и конец обработки прерывания (EOI).
    note: После настройки все линии запрещены, кроме IRQ 2 (каскад ведомого). Ложные
      прерывания IRQ 7 и IRQ 15 (векторы 39 и 47) обрабатываются здесь: у IRQ 7 нет EOI, у
      IRQ 15 -- только ведущему.
*)
module KPic;

import KIdt, Machine;

const
  Base* = 32;           (* вектор IRQ 0 *)
  Master = 20H;         (* порты ведущего: команда, данные -- Master + 1 *)
  Slave = 0A0H;         (* порты ведомого *)
  Eoi = 20H;            (* команда конца прерывания *)

(*@ purpose: Короткая пауза между командами контроллеру (запись в порт 80h).
    modifies: io
*)
procedure Delay;
begin
  Machine.Out8(80H, 0)
end Delay;

(*@ purpose: Разрешить линию irq: снять её бит в маске своего контроллера.
    pre 20: (irq >= 0) & (irq < 16)
    modifies: io
    example: Enable(0) -- таймер
*)
procedure Enable*(irq: integer);
  var port, bit, mask: integer;
begin
  assert((irq >= 0) & (irq < 16), 20);
  if irq < 8 then port := Master + 1; bit := irq else port := Slave + 1; bit := irq - 8 end;
  mask := Machine.In8(port);
  if mask div ash(1, bit) mod 2 = 1 then Machine.Out8(port, mask - ash(1, bit)) end
end Enable;

(*@ purpose: Запретить линию irq: поставить её бит в маске своего контроллера.
    pre 20: (irq >= 0) & (irq < 16)
    modifies: io
    example: Disable(11) -- линия процесса-драйвера до его ответа
*)
procedure Disable*(irq: integer);
  var port, bit, mask: integer;
begin
  assert((irq >= 0) & (irq < 16), 20);
  if irq < 8 then port := Master + 1; bit := irq else port := Slave + 1; bit := irq - 8 end;
  mask := Machine.In8(port);
  if mask div ash(1, bit) mod 2 = 0 then Machine.Out8(port, mask + ash(1, bit)) end
end Disable;

(*@ purpose: Обработчик линии irq -- процедура с клаузой interrupt по адресу entry
      (Machine.ProcAdr), вектор Base + irq.
    pre 20: (irq >= 0) & (irq < 16) & (entry # 0)
    modifies: IDT
    example: Route(11, Machine.ProcAdr(Line11)) -- KDev
*)
procedure Route*(irq: integer; entry: longint);
begin
  assert((irq >= 0) & (irq < 16) & (entry # 0), 20);
  KIdt.Set(Base + irq, entry, 0)
end Route;

(*@ purpose: Линия irq в обслуживании (бит регистра ISR своего контроллера): прерывание 7 или
      15 без него -- ложное.
    pre 20: (irq >= 0) & (irq < 16)
    modifies: io
    example: if ~Serving(7) then ложное end
*)
procedure Serving*(irq: integer): boolean;
  var result: boolean; port, bit: integer;
begin
  assert((irq >= 0) & (irq < 16), 20);
  if irq < 8 then port := Master; bit := irq else port := Slave; bit := irq - 8 end;
  Machine.Out8(port, 0BH);
  result := Machine.In8(port) div ash(1, bit) mod 2 = 1;
  return result
end Serving;

(*@ purpose: Конец ложного прерывания линии irq (7 или 15, Serving -- ложь): ведомый его не
      обслуживает, ведущему (каскад) -- EOI, если irq у ведомого.
    pre 20: (irq >= 0) & (irq < 16)
    modifies: io
    example: Stray(15)
*)
procedure Stray*(irq: integer);
begin
  assert((irq >= 0) & (irq < 16), 20);
  if irq >= 8 then Machine.Out8(Master, Eoi) end
end Stray;

(*@ purpose: Конец обработки прерывания линии irq (ведомому -- тоже, если irq >= 8).
    pre 20: (irq >= 0) & (irq < 16)
    modifies: io
    example: Done(1) в конце обработчика клавиатуры
*)
procedure Done*(irq: integer);
begin
  assert((irq >= 0) & (irq < 16), 20);
  if irq >= 8 then Machine.Out8(Slave, Eoi) end;
  Machine.Out8(Master, Eoi)
end Done;

(*@ purpose: Ложное прерывание IRQ 7 (вектор 39): без EOI.
    interrupt: вектор 39
    modifies: -
*)
procedure Spurious7;
begin
end Spurious7;

(*@ purpose: Ложное прерывание IRQ 15 (вектор 47): EOI только ведущему.
    interrupt: вектор 47
    modifies: io
*)
procedure Spurious15;
begin
  Machine.Out8(Master, Eoi)
end Spurious15;

(*@ purpose: Настроить оба контроллера (векторы Base.., каскад на IRQ 2), запретить все линии
      кроме каскада, поставить обработчики ложных прерываний.
    modifies: io
    example: Setup в теле модуля
*)
procedure Setup;
begin
  Machine.Out8(Master, 11H); Delay; Machine.Out8(Slave, 11H); Delay;
  Machine.Out8(Master + 1, Base); Delay; Machine.Out8(Slave + 1, Base + 8); Delay;
  Machine.Out8(Master + 1, 4); Delay; Machine.Out8(Slave + 1, 2); Delay;
  Machine.Out8(Master + 1, 1); Delay; Machine.Out8(Slave + 1, 1); Delay;
  Machine.Out8(Master + 1, 0FBH); Machine.Out8(Slave + 1, 0FFH);
  KIdt.Set(Base + 7, Machine.ProcAdr(Spurious7), 0);
  KIdt.Set(Base + 15, Machine.ProcAdr(Spurious15), 0)
end Setup;

begin
  Setup
end KPic.
