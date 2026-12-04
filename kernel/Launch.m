(*@ module: Launch
    kind: main
    purpose: Пускач процессов ядра (docs/KERNEL.md, раздел 11): каждый модуль Multiboot (QEMU
      -initrd "a.app,b.app") -- образ процесса; пускач запускает их все, ждёт, пока они
      кончатся, и кончает работу машины с кодом первого процесса, кончившегося неудачно
      (иначе 0), как okcsys на Linux. Неверный образ -- сообщение в COM2 и код 2.
    note: KSys импортирован ради порядка тел модулей: до тела пускача должны быть настроены
      системные вызовы и через KTimer -- IDT (KIdt), контроллер прерываний (KPic) и таймер;
      иначе первое исключение процесса (страница стека по требованию) уходит в IDT BIOS.
*)
module Launch;

import KExit, KMem, KSys, KTask, KUser, Serial;

const NoImage = 2;   (* код: образ неверен *)

var
  procs: array KUser.Max of integer;   (* номера запущенных процессов *)
  started, status, i: integer;

(*@ purpose: Запустить образ модуля Multiboot номер k; неверный -- сообщение и код NoImage.
    pre 20: (k >= 0) & (k < KMem.Modules()) & (started < len(procs))
    modifies: procs, started, status, задачи, io
    example: Load(0)
*)
procedure Load(k: integer);
  var a, n: longint; p: integer; name: array 64 of char;
begin
  assert((k >= 0) & (k < KMem.Modules()) & (started < len(procs)), 20);
  KMem.Module(k, a, n); p := KUser.Start(a, n);
  if p = KUser.None then
    KMem.Name(k, name);
    Serial.Text(Serial.Com2, "launch: bad image "); Serial.Text(Serial.Com2, name);
    Serial.Put(Serial.Com2, 0AX);
    if status = 0 then status := NoImage end
  else procs[started] := p; inc(started)
  end
end Load;

begin
  started := 0; status := 0;
  for i := 0 to KMem.Modules() - 1 do
    if started < len(procs) then Load(i) end
  end;
  KTask.Join;
  for i := 0 to started - 1 do
    if status = 0 then status := KUser.Status(procs[i]) end
  end;
  KExit.Stop(status)
end Launch.
