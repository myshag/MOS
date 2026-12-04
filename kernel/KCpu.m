(*@ module: KCpu
    kind: system
    purpose: Таблица дескрипторов GDT ядра с сегментом задачи (TSS): отдельные стеки (IST)
      для двойной ошибки и отказа страницы, чтобы о переполнении стека можно было сообщить;
      сегменты кольца 3 и команда syscall для процессов (docs/KERNEL.md, раздел 11).
    note: Раскладка GDT начинается как у boot.asm (08h -- код, 10h -- данные), поэтому после
      lgdt сегментные регистры не перезагружаются; 18h -- пусто, 20h -- данные кольца 3, 28h --
      код кольца 3 (порядок, которого требует sysret: STAR[63:48] = 18h), 30h -- TSS (16
      байтов). В TSS заняты RSP0 (смещение 4: стек ядра при прерывании в кольце 3; его меняет
      KTask), IST1 и IST2 (24h и 2Ch); за TSS (смещение 104) -- карта портов: 8192 байта по
      биту на порт (1 -- закрыт кольцу 3) и замыкающий байт FFh; сначала все порты закрыты,
      открывает их KTask для процесса-драйвера (docs/KERNEL.md, раздел 18). Если программа
      даёт okc_syscall (KSys), включается syscall: вход -- Machine.SysEntry.
*)
module KCpu;

import Machine;

const
  Code* = 8;            (* селектор кода *)
  UserData* = 23H;      (* селектор данных кольца 3 *)
  UserCode* = 2BH;      (* селектор кода кольца 3 *)
  Double* = 1;          (* номер стека IST для двойной ошибки *)
  Paging* = 2;          (* номер стека IST для отказа страницы *)
  Task = 30H;           (* селектор TSS *)
  Efer = 0C0000080H; Star = 0C0000081H; LStar = 0C0000082H; FMask = 0C0000084H;   (* MSR *)
  Masked = 700H;        (* флаги, которые syscall сбрасывает: TF, IF, DF *)
  TssSize = 104;        (* размер TSS в байтах (без карты портов) *)
  MapSize* = 8192;      (* байтов карты портов: 65536 портов *)
  TssWords = 1039;      (* слов под TSS, карту и замыкающий байт *)
  StackWords = 2048;    (* размер стека IST: 16 КиБ *)

var
  gdt: array 8 of longint;        (* 0, код, данные, 0, данные 3, код 3, TSS (два слова) *)
  gdtr: array 2 of longint;       (* предел (2 байта) и адрес (8 байтов) *)
  tss: array TssWords of longint;
  double, paging: array StackWords of longint;

(*@ purpose: Описатель TSS по адресу base (младшее слово; старшее -- 0 для base < 4 ГиБ).
    pre 20: (base > 0) & (base < 40000000H)
    modifies: -
    example: TssLow(201000H) = 0000892010002068H
*)
procedure TssLow(base: longint): longint;
  var result: longint;
begin
  assert((base > 0) & (base < 40000000H), 20);
  result := TssSize + MapSize + base mod 1000000H * 10000H + 89H * 10000000000H
    + base div 1000000H * 100000000000000H;
  return result
end TssLow;

(*@ purpose: Загрузить GDT с TSS и регистр задачи; в TSS -- вершины стеков IST; включить
      syscall, если у программы есть его вход.
    modifies: gdt, gdtr, tss, io
    example: Setup в теле модуля
*)
procedure Setup;
  var t: longint;
begin
  t := Machine.Adr(tss);
  Machine.Put64(t + 24H, Machine.Adr(double) + StackWords * 8);
  Machine.Put64(t + 2CH, Machine.Adr(paging) + StackWords * 8);
  Machine.Put16(t + 66H, TssSize); Machine.Fill(t + TssSize, MapSize + 1, 0FFH);
  gdt[1] := 00AF9A000000FFFFH; gdt[2] := 00CF92000000FFFFH;
  gdt[3] := 0; gdt[4] := 00CFF2000000FFFFH; gdt[5] := 00AFFA000000FFFFH;
  gdt[6] := TssLow(t); gdt[7] := 0;
  Machine.Put16(Machine.Adr(gdtr), len(gdt) * 8 - 1);
  Machine.Put64(Machine.Adr(gdtr) + 2, Machine.Adr(gdt));
  Machine.Lgdt(Machine.Adr(gdtr));
  Machine.Ltr(Task);
  if Machine.SysEntry() # 0 then
    Machine.WrMsr(Efer, Machine.RdMsr(Efer) div 2 * 2 + 1);
    Machine.WrMsr(Star, 18H * 1000000000000H + Code * 100000000H);
    Machine.WrMsr(LStar, Machine.SysEntry()); Machine.WrMsr(FMask, Masked)
  end
end Setup;

(*@ purpose: Адрес поля RSP0 в TSS (стек ядра для прерываний в кольце 3; его пишет KTask).
    post 60: result > 0
    modifies: -
    example: KTask.Kernel(Rsp0())
*)
procedure Rsp0*(): longint;
  var result: longint;
begin
  result := Machine.Adr(tss) + 4;
  assert(result > 0, 60);
  return result
end Rsp0;

(*@ purpose: Адрес карты портов в TSS (MapSize байтов; её пишет KTask).
    post 60: result > 0
    modifies: -
    example: KTask.Ports(IoMap())
*)
procedure IoMap*(): longint;
  var result: longint;
begin
  result := Machine.Adr(tss) + TssSize;
  assert(result > 0, 60);
  return result
end IoMap;

begin
  Setup
end KCpu.
