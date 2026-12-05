(*@ module: KAcpi
    kind: system
    purpose: Таблицы ACPI (docs/KERNEL.md, раздел 19): найти таблицу по подписи -- DMAR (IOMMU
      VT-d) и другие. Указатель RSDP ищется в EBDA и в области BIOS E0000h--FFFFFh, таблицы
      -- через RSDT (адреса по 32 бита) или XSDT (по 64, ACPI 2.0 и новее).
    note: Таблицы лежат в памяти машины ниже 1 ГиБ, отображённой в ядре сама на себя; таблица
      выше Top не читается (её как будто нет). Контрольные суммы проверяются у RSDP и у
      найденной таблицы.
*)
module KAcpi;

import Machine;

const
  Rsd = 2052545020445352H;   (* "RSD PTR " *)
  Top = 40000000H;           (* таблицы читаются ниже 1 ГиБ *)
  Head = 36;                 (* заголовок таблицы: подпись +0, длина +4 *)

(*@ purpose: Сумма n байтов с адреса a по модулю 256 -- 0 у верной структуры ACPI.
    pre 20: (a > 0) & (n >= 0)
    post 60: (result >= 0) & (result < 256)
    modifies: -
    example: Sum(rsdp, 20) = 0
*)
procedure Sum(a, n: longint): integer;
  var result: integer; i: longint;
begin
  assert((a > 0) & (n >= 0), 20);
  result := 0;
  for i := 0 to n - 1 do result := short((result + Machine.Get8(a + i)) mod 256) end;
  assert((result >= 0) & (result < 256), 60);
  return result
end Sum;

(*@ purpose: RSDP в n байтах с адреса a (по 16 байтов); 0 -- нет.
    pre 20: (a > 0) & (n >= 0)
    modifies: -
    example: Scan(0E0000H, 20000H)
*)
procedure Scan(a, n: longint): longint;
  var result, p: longint;
begin
  assert((a > 0) & (n >= 0), 20);
  result := 0; p := a;
  (*@ invariant -: RSDP до p нет
      variant: a + n - p
  *)
  while (result = 0) & (p + 20 <= a + n) do
    if (Machine.Get64(p) = Rsd) & (Sum(p, 20) = 0) then result := p end;
    p := p + 16
  end;
  return result
end Scan;

(*@ purpose: Таблица по адресу t (из RSDT или XSDT) с подписью sig и верной суммой: адрес;
      0 -- не она или выше Top.
    modifies: -
    example: Check(t, 52414D44H)
*)
procedure Check(t: longint; sig: longint): longint;
  var result: longint;
begin
  result := 0;
  if (t > 0) & (t + Head <= Top) then
    if (Machine.Get32(t) = sig) & (t + Machine.Get32(t + 4) <= Top) then
      if Sum(t, Machine.Get32(t + 4)) = 0 then result := t end
    end
  end;
  return result
end Check;

(*@ purpose: Таблица с подписью sig в RSDT (wide ложно) или XSDT (истинно) по адресу sdt; 0 --
      нет.
    pre 20: (sdt > 0) & (sdt + Head <= Top)
    modifies: -
    example: Find(xsdt, true, 52414D44H)
*)
procedure Find(sdt: longint; wide: boolean; sig: longint): longint;
  var result, n, i: longint;
begin
  assert((sdt > 0) & (sdt + Head <= Top), 20);
  result := 0; n := Machine.Get32(sdt + 4) - Head;
  if wide then n := n div 8 else n := n div 4 end;
  for i := 0 to n - 1 do
    if (result = 0) & wide then result := Check(Machine.Get64(sdt + Head + 8 * i), sig)
    elsif result = 0 then result := Check(Machine.Get32(sdt + Head + 4 * i), sig)
    end
  end;
  return result
end Find;

(*@ purpose: Таблица ACPI с подписью sig (4 знака в младших байтах, как в памяти: "DMAR" --
      52414D44H); 0 -- нет ACPI или такой таблицы.
    pre 20: (sig > 0) & (sig < 100000000H)
    modifies: -
    example: Table(52414D44H) -- DMAR у QEMU с intel-iommu
*)
procedure Table*(sig: longint): longint;
  var result, rsdp, sdt: longint; wide: boolean;
begin
  assert((sig > 0) & (sig < 100000000H), 20);
  result := 0; rsdp := 0;
  if Machine.Get16(40EH) > 0 then rsdp := Scan(Machine.Get16(40EH) * 16, 1024) end;
  if rsdp = 0 then rsdp := Scan(0E0000H, 20000H) end;
  if rsdp # 0 then
    wide := (Machine.Get8(rsdp + 15) >= 2) & (Machine.Get64(rsdp + 24) # 0);
    if wide then sdt := Machine.Get64(rsdp + 24) else sdt := Machine.Get32(rsdp + 16) end;
    if (sdt > 0) & (sdt + Head <= Top) then result := Find(sdt, wide, sig) end
  end;
  return result
end Table;

end KAcpi.
