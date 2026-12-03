(*@ module: KCpu
    kind: system
    purpose: Таблица дескрипторов GDT ядра с сегментом задачи (TSS): отдельные стеки (IST)
      для двойной ошибки и отказа страницы, чтобы о переполнении стека можно было сообщить.
    note: Раскладка GDT та же, что у boot.asm (08h -- код, 10h -- данные), поэтому после lgdt
      сегментные регистры не перезагружаются; 18h -- TSS (16 байтов). В TSS заняты только
      IST1 и IST2 (смещения 24h и 2Ch); карты портов нет (её смещение -- 104).
*)
module KCpu;

import Machine;

const
  Code* = 8;            (* селектор кода *)
  Double* = 1;          (* номер стека IST для двойной ошибки *)
  Paging* = 2;          (* номер стека IST для отказа страницы *)
  Task = 18H;           (* селектор TSS *)
  TssSize = 104;        (* размер TSS в байтах *)
  StackWords = 2048;    (* размер стека IST: 16 КиБ *)

var
  gdt: array 5 of longint;        (* 0, код, данные, TSS (два слова) *)
  gdtr: array 2 of longint;       (* предел (2 байта) и адрес (8 байтов) *)
  tss: array 13 of longint;
  double, paging: array StackWords of longint;

(*@ purpose: Описатель TSS по адресу base (младшее слово; старшее -- 0 для base < 4 ГиБ).
    pre 20: (base > 0) & (base < 40000000H)
    modifies: -
    example: TssLow(201000H) = 0000892010000067H
*)
procedure TssLow(base: longint): longint;
  var result: longint;
begin
  assert((base > 0) & (base < 40000000H), 20);
  result := TssSize - 1 + base mod 1000000H * 10000H + 89H * 10000000000H
    + base div 1000000H * 100000000000000H;
  return result
end TssLow;

(*@ purpose: Загрузить GDT с TSS и регистр задачи; в TSS -- вершины стеков IST.
    modifies: gdt, gdtr, tss, io
    example: Setup в теле модуля
*)
procedure Setup;
  var t: longint;
begin
  t := Machine.Adr(tss);
  Machine.Put64(t + 24H, Machine.Adr(double) + StackWords * 8);
  Machine.Put64(t + 2CH, Machine.Adr(paging) + StackWords * 8);
  Machine.Put16(t + 66H, TssSize);
  gdt[1] := 00AF9A000000FFFFH; gdt[2] := 00CF92000000FFFFH;
  gdt[3] := TssLow(t); gdt[4] := 0;
  Machine.Put16(Machine.Adr(gdtr), len(gdt) * 8 - 1);
  Machine.Put64(Machine.Adr(gdtr) + 2, Machine.Adr(gdt));
  Machine.Lgdt(Machine.Adr(gdtr));
  Machine.Ltr(Task)
end Setup;

begin
  Setup
end KCpu.
