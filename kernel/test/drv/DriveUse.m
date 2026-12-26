(*@ module: DriveUse
    kind: main
    purpose: Клиент сервисов Blk и Spare: диски, которые ведут драйверы в двух других
      процессах кольца 3 (docs/KERNEL.md, раздел 18; у Blk -- два диска, у Spare -- один):
      число дисков, размер, сектор 0 каждого диска, запись и чтение сектора 1, сектор за
      концом диска.
*)
module DriveUse;

import Blk, Out, Spare;

var
  err, u, n: integer;
  data, back: Blk.Data;
  other: Spare.Data;

(*@ purpose: Напечатать текст из d до 0X (не больше 40 знаков).
    modifies: io
*)
procedure Show(d: array of char);
  var j: integer;
begin
  j := 0;
  (*@ invariant -: знаки до j напечатаны
      variant: 40 - j
  *)
  while (j < 40) & (j < len(d)) & (d[j] # 0X) do Out.Char(d[j]); inc(j) end;
  Out.Ln
end Show;

(*@ purpose: Напечатать имя s и код ошибки e.
    modifies: io
*)
procedure Code(s: array of char; e: integer);
begin
  Out.String(s); Out.String(" err "); Out.Int(e, 0); Out.Ln
end Code;

begin
  n := Blk.Units(err); Out.String("units "); Out.Int(n, 0); Out.Ln;
  Out.String("size "); Out.Int(short(Blk.Size(0, err)), 0); Out.Ln;
  for u := 0 to n - 1 do
    Blk.Read(u, 0, data, err); Out.String("disk "); Out.Int(u, 0); Out.String(": "); Show(data)
  end;
  data := "written by the driver";
  Blk.Write(1, 1, data, err); Code("write 1:1", err);
  Blk.Read(1, 1, back, err); Out.String("1:1: "); Show(back);
  Blk.Read(0, 5000, back, err); Code("read 0:5000", err);
  Blk.Read(2, 0, back, err); Code("read 2:0", err);
  Spare.Read(0, 0, other, err); Out.String("spare: "); Show(other);
  other := "spare sector";
  Spare.Write(0, 1, other, err); Spare.Read(0, 1, other, err); Out.String("spare 0:1: ");
  Show(other)
end DriveUse.
