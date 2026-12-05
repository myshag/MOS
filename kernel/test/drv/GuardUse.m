(*@ module: GuardUse
    kind: main
    purpose: Клиент сервиса Disk: диски virtio 1.0, которые ведёт драйвер в другом процессе
      кольца 3 за IOMMU (docs/KERNEL.md, раздел 19): число дисков, сектор 0 каждого, запись и
      чтение сектора 1 (DMA в буферы драйвера проходит), проверка IOMMU на диске 1 (DMA в
      чужую память не проходит, она цела).
*)
module GuardUse;

import Disk, Out;

var
  err, u, n, r: integer;
  data, back: Disk.Data;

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

(*@ purpose: Напечатать имя s и да (yes) или нет (no) по b.
    modifies: io
*)
procedure Say(s: array of char; b: boolean);
begin
  Out.String(s);
  if b then Out.String("yes") else Out.String("no") end;
  Out.Ln
end Say;

begin
  n := Disk.Units(err); Out.String("units "); Out.Int(n, 0); Out.Ln;
  Out.String("size "); Out.Int(short(Disk.Size(0, err)), 0); Out.Ln;
  for u := 0 to n - 1 do
    Disk.Read(u, 0, data, err); Out.String("disk "); Out.Int(u, 0); Out.String(": "); Show(data)
  end;
  data := "written through the iommu";
  Disk.Write(0, 1, data, err); Out.String("write 0:1 err "); Out.Int(err, 0); Out.Ln;
  Disk.Read(0, 1, back, err); Out.String("0:1: "); Show(back);
  r := Disk.Probe(1, err);
  Say("probe blocked: ", r mod 2 = Disk.Blocked);
  Say("victim intact: ", r div Disk.Intact mod 2 = 1);
  Disk.Read(0, 0, back, err); Out.String("disk 0 again: "); Show(back)
end GuardUse.
