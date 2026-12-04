(*@ module: Disk
    kind: main
    purpose: Диск ядра (KBlk): ktest.sh запускает QEMU с диском из Disk.disk (текст в
      секторе 0). Программа выводит размер и текст сектора 0, пишет сектор 1 и читает его
      обратно, затем проверяет, что сектор 0 не изменился и что диск прерывал.
*)
module Disk;

import KBlk, Out;

var a, b: array KBlk.Sector of char; i: integer; ok: boolean;

begin
  if ~KBlk.Present() then Out.String("no disk"); Out.Ln; halt(1) end;
  Out.String("sectors: "); Out.LongInt(KBlk.Size(), 0); Out.Ln;
  ok := KBlk.Read(0, a);
  Out.String("sector 0: "); Out.String(a); Out.Ln;
  i := 0;
  (*@ invariant -: a[0..i) заполнены
      variant: KBlk.Sector - i
  *)
  while i < KBlk.Sector do a[i] := chr(ord("A") + i mod 26); inc(i) end;
  a[KBlk.Sector - 1] := 0X;
  ok := ok & KBlk.Write(1, a) & KBlk.Read(1, b);
  Out.String("sector 1: "); Out.Char(b[0]); Out.Char(b[25]); Out.Char(b[26]);
  Out.Int(len(b), 4); Out.Ln;
  i := 0;
  (*@ invariant -: a[0..i) = b[0..i)
      variant: KBlk.Sector - i
  *)
  while (i < KBlk.Sector) & (a[i] = b[i]) do inc(i) end;
  if (i = KBlk.Sector) & ok & KBlk.Read(0, b) & (b[0] = "M") then Out.String("same")
  else Out.String("different at "); Out.Int(i, 0)
  end;
  Out.Ln;
  if KBlk.Interrupts() > 0 then Out.String("interrupts: yes") else Out.String("interrupts: no")
  end;
  Out.Ln
end Disk.
