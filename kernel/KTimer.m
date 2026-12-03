(*@ module: KTimer
    kind: system
    purpose: Таймер ядра: канал 0 микросхемы 8253 (PIT) прерывает Hz раз в секунду (IRQ 0);
      счётчик миллисекунд с запуска и ожидание.
    note: Тело модуля разрешает прерывания (sti). Счётчик читается volatile (Machine.Get64),
      чтобы цикл ожидания видел его изменения из обработчика.
*)
module KTimer;

import KIdt, KPic, Machine;

const
  Hz = 1000;            (* прерываний в секунду: одно -- миллисекунда *)
  Clock = 1193182;      (* частота PIT, Гц *)

var ticks: longint;     (* прерываний с запуска *)

(*@ purpose: Прерывание таймера (IRQ 0): ещё одна миллисекунда.
    interrupt: IRQ 0, вектор 32
    modifies: ticks, io
*)
procedure Tick;
begin
  inc(ticks); KPic.Done(0)
end Tick;

(*@ purpose: Миллисекунд с запуска таймера.
    post 60: result >= 0
    modifies: -
    example: Now() = 0 сразу после запуска
*)
procedure Now*(): longint;
  var result: longint;
begin
  result := Machine.Get64(Machine.Adr(ticks));
  assert(result >= 0, 60);
  return result
end Now;

(*@ purpose: Ждать ms миллисекунд (процессор спит до прерываний).
    pre 20: ms >= 0
    modifies: io
    example: Wait(10)
*)
procedure Wait*(ms: longint);
  var stop: longint;
begin
  assert(ms >= 0, 20);
  stop := Now() + ms;
  (*@ invariant -: прошло меньше ms миллисекунд
      variant: stop - Now()
  *)
  while Now() < stop do Machine.Hlt end
end Wait;

(*@ purpose: Запустить PIT (режим 2, делитель Clock div Hz), поставить обработчик, разрешить
      IRQ 0 и прерывания.
    modifies: ticks, io
    example: Setup в теле модуля
*)
procedure Setup;
  var d: integer;
begin
  ticks := 0; d := Clock div Hz;
  KIdt.Set(KPic.Base, Machine.ProcAdr(Tick), 0);
  Machine.Out8(43H, 34H);
  Machine.Out8(40H, d mod 256); Machine.Out8(40H, d div 256);
  KPic.Enable(0);
  Machine.Sti
end Setup;

begin
  Setup
end KTimer.
