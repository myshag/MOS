(*@ module: DriveUse
    kind: main
    purpose: Клиент сервиса Blk: диск, который ведёт драйвер в другом процессе кольца 3
      (docs/KERNEL.md, раздел 18) -- размер, сектор 0, запись и чтение сектора 1.
*)
module DriveUse;

import Blk, Out;

var
  err: integer;
  n: longint;
  data, back: Blk.Data;
  i: integer;

(*@ purpose: Напечатать текст из data до 0X (не больше 40 знаков).
    modifies: io
*)
procedure Show(d: Blk.Data);
  var j: integer;
begin
  j := 0;
  (*@ invariant -: знаки до j напечатаны
      variant: 40 - j
  *)
  while (j < 40) & (d[j] # 0X) do Out.Char(d[j]); inc(j) end;
  Out.Ln
end Show;

begin
  n := Blk.Size(err);
  Out.String("size "); Out.Int(short(n), 0); Out.String(" err "); Out.Int(err, 0); Out.Ln;
  Blk.Read(0, data, err); Out.String("sector 0: "); Show(data);
  for i := 0 to Blk.Sector - 1 do data[i] := 0X end;
  data := "written by the driver";
  Blk.Write(1, data, err); Out.String("write 1 err "); Out.Int(err, 0); Out.Ln;
  Blk.Read(1, back, err); Out.String("sector 1: "); Show(back);
  Blk.Read(5000, back, err); Out.String("read 5000 err "); Out.Int(err, 0); Out.Ln
end DriveUse.
