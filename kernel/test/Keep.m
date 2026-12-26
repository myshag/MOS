(*@ module: Keep
    kind: system
    purpose: Хранилище состояния сервисов KStore (docs/KERNEL.md, раздел 16): ktest.sh
      запускает QEMU с диском из Keep.disk (чужой диск -- каталог пуст); запись, чтение,
      данные больше сектора, перезапись, мало места.
*)
module Keep;

import KStore, Machine, Out;

var
  a, b: array 1200 of char;
  key, big: array 16 of char;
  i: integer;
  n: longint;

begin
  key := "/svc/Keep"; big := "/svc/Big";
  n := KStore.Load(Machine.Adr(key), 9, Machine.Adr(b), len(b));
  Out.String("empty: "); Out.LongInt(n, 0); Out.Ln;
  a := "first state";
  if KStore.Save(Machine.Adr(key), 9, Machine.Adr(a), 12) then Out.String("saved") end;
  n := KStore.Load(Machine.Adr(key), 9, Machine.Adr(b), len(b));
  Out.String(" "); Out.LongInt(n, 0); Out.String(" "); Out.String(b); Out.Ln;
  (*@ invariant -: a[0..i) заполнены
      variant: len(a) - i
  *)
  for i := 0 to len(a) - 1 do a[i] := chr(ord("a") + i mod 26) end;
  if KStore.Save(Machine.Adr(big), 8, Machine.Adr(a), len(a)) then Out.String("big saved") end;
  n := KStore.Load(Machine.Adr(big), 8, Machine.Adr(b), len(b)); i := 0;
  (*@ invariant -: a[0..i) = b[0..i)
      variant: len(a) - i
  *)
  while (i < len(a)) & (a[i] = b[i]) do inc(i) end;
  Out.String(" "); Out.LongInt(n, 0); Out.String(" same "); Out.Int(i, 0); Out.Ln;
  a := "second";
  if KStore.Save(Machine.Adr(key), 9, Machine.Adr(a), 7) then Out.String("again") end;
  n := KStore.Load(Machine.Adr(key), 9, Machine.Adr(b), len(b));
  Out.String(" "); Out.LongInt(n, 0); Out.String(" "); Out.String(b); Out.Ln;
  n := KStore.Load(Machine.Adr(big), 8, Machine.Adr(b), 100);
  Out.String("small room: "); Out.LongInt(n, 0); Out.Ln
end Keep.
