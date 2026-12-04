(*@ module: KSys
    kind: system
    purpose: Системные вызовы процессов (docs/KERNEL.md, раздел 11): okc_syscall -- его
      вызывает вход syscall (Machine.SysEntry) с номером и аргументами из регистров
      процесса. Exit (0) -- конец процесса, Write (1) -- вывод байтов в COM1 (fd 1) или COM2
      (fd 2), Now (2) -- миллисекунды таймера.
    note: Адреса процесса проверяются: буфер Write -- внутри [KVm.Low, KVm.High); страницы
      кучи и стека, которых ещё нет, даёт отказ страницы (KUser.Fault), чужой адрес --
      ловушка процесса. Неизвестный номер или неверный аргумент -- результат -1.
*)
module KSys;

import KTimer, KUser, KVm, Machine, Serial;

const
  Exit* = 0; Write* = 1; Now* = 2;   (* номера вызовов *)
  Bad = -1;                          (* результат: вызов неверен *)

(*@ purpose: Вывести n байтов процесса с адреса a в COM1 (fd = 1) или COM2 (fd = 2); результат
      -- n или Bad.
    modifies: io
    example: Put(1, адрес "hi", 2) = 2
*)
procedure Put(fd, a, n: longint): longint;
  var result, i: longint; port: integer;
begin
  result := Bad;
  if ((fd = 1) or (fd = 2)) & (n >= 0) & (a >= KVm.Low) & (a <= KVm.High - n) then
    if fd = 1 then port := Serial.Com1 else port := Serial.Com2 end;
    for i := 0 to n - 1 do Serial.Put(port, chr(short(Machine.Get8(a + i)))) end;
    result := n
  end;
  return result
end Put;

(*@ purpose: okc_syscall: системный вызов n с аргументами a, b, c, d текущего процесса.
    symbol: okc_syscall
    modifies: процессы, io
    example: Machine.Syscall(1, 1, адрес, 5, 0) в процессе -- Call(1, 1, адрес, 5, 0)
*)
procedure Call(n, a, b, c, d: longint): longint;
  var result: longint;
begin
  result := Bad;
  if KUser.Current() = KUser.None then
  elsif n = Exit then KUser.Exit(short(a))
  elsif n = Write then result := Put(a, b, c)
  elsif n = Now then result := KTimer.Now()
  end;
  return result
end Call;

end KSys.
