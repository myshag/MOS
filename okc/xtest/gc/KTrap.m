(*@ module: KTrap
    kind: system
    purpose: Перехват ловушки предусловия сервиса для проверки KSvc на Linux (docs/KERNEL.md,
      раздел 13): тот же интерфейс Catch и Last, что у kernel/KTrap.m, а ловушку вида 15
      изображает Fire -- на Linux okc_trap даёт рантайм C.
*)
module KTrap;

import Machine;

var
  catch, lname: longint;   (* перехватчик; адрес имени модуля последней ловушки *)
  lcode, lline: integer;   (* её код и строка *)

(*@ purpose: Передавать ловушки вида 15 процедуре по адресу fn (0 -- не передавать).
    modifies: catch
    example: Catch(Machine.ProcAdr(Caught)) в KSvc
*)
procedure Catch*(fn: longint);
begin
  catch := fn
end Catch;

(*@ purpose: Последняя ловушка вида 15: код, адрес имени модуля и строка.
    modifies: code, name, line
    example: Last(code, name, line) в перехватчике
*)
procedure Last*(var code: integer; var name: longint; var line: integer);
begin
  code := lcode; name := lname; line := lline
end Last;

(*@ purpose: Ловушка вида 15 с кодом code в строке line модуля name (адрес строки с 0X): как
      kernel/KTrap.Trap -- запомнить и передать перехватчику.
    modifies: lcode, lname, lline, всё, что меняет перехватчик
    example: Fire(21, адрес "Store", 58)
*)
procedure Fire*(code: integer; name: longint; line: integer);
begin
  lcode := code; lname := name; lline := line;
  if catch # 0 then Machine.Call(catch, 0) end
end Fire;

end KTrap.
