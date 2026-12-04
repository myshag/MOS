(*@ module: XProcTest
    kind: test
    purpose: Владельцы обменной кучи и уборка за кончившимся процессом (K-4) на Linux:
      проверка действует от имени процессов 0 и 1 (KProc.Act). Процесс 0 передаёт процессу 1
      серверный конец в сообщении и шлёт ему два списка, затем кончается (KChan.Reap): его
      объект освобождён, его конец закрыт, а сообщения в пути и переданный конец остаются
      процессу 1; принятое процессом 1 убирается с его концом. Имя, закреплённое за процессом
      0, другой процесс принять не может, а после конца процесса 0 его нет.
    note: Переменные, значения которых убрало ядро, -- переменные модуля: кончившийся
      процесс их уже не трогает.
*)
module XProcTest;

import KChan, KProc, KXHeap, Out;

type
  Line = linear pointer to LineDesc;
  LineDesc = record len: integer; next: Line end;
  P = contract
    client Line;
    rest Open: Line -> Open
  end;
  Box = linear pointer to BoxDesc;
  BoxDesc = record s: server of P end;
  Q = contract
    client Box;
    rest Open: Box -> Open
  end;

var
  c: client of P;   (* конец процесса 0 *)
  x, z: Line;       (* объекты процессов 0 и 1 (z -- принятый) *)

(*@ purpose: Список длин 1 .. n.
    modifies: -
*)
procedure Lines(n: integer): Line;
  var result, node: Line; i: integer;
begin
  result := nil;
  for i := n to 1 by -1 do
    new(node); node.len := i; node.next := result; result := node
  end;
  return result
end Lines;

(*@ purpose: Сумма длин списка l.
    modifies: -
*)
procedure Sum(var l: Line): integer;
  var result: integer;
begin
  result := 0;
  if l # nil then result := l.len + Sum(l.next) end;
  return result
end Sum;

(*@ purpose: Напечатать число живых объектов.
    modifies: io
*)
procedure Live;
begin
  Out.String("live "); Out.Int(short(KXHeap.Live()), 0); Out.Ln
end Live;

(*@ purpose: Сообщения, концы и объекты двух процессов; конец процесса 0.
    modifies: c, x, z, io
*)
procedure Messages;
  var s, s1: server of P; c2: client of Q; s2: server of Q; box, b2: Box; m, r: Line;
    n: integer;
begin
  KProc.Act(-1); channel(c2, s2);
  KProc.Act(0); channel(c, s); new(box); box.s := s; send(c2, box);
  KProc.Act(1);
  if receive(s2, b2) then s1 := b2.s end;
  dispose(b2);
  KProc.Act(0); m := Lines(3); send(c, m); m := Lines(2); send(c, m); x := Lines(1);
  Live;
  KProc.Act(-1); KChan.Reap(2);
  Live;
  KProc.Act(1); n := 0;
  if receive(s1, r) then n := Sum(r) end;
  dispose(r);
  if receive(s1, z) then n := n + 100 * Sum(z) end;
  if closed(s1) then Out.String("closed ") else Out.String("open ") end;
  Out.Int(n, 0); Out.Ln;
  dispose(s1); Live;
  KProc.Act(-1); KChan.Reap(3); dispose(c2); dispose(s2);
  Live
end Messages;

(*@ purpose: Имя, закреплённое за процессом 0.
    modifies: io
*)
procedure Names;
  var sv: server of P; cc: client of P;
begin
  KProc.Act(-1); KChan.Bind("/svc/t", 0);
  KProc.Act(1);
  if accept(sv, "/svc/t") then Out.String("accept other?") else Out.String("accept other: no") end;
  Out.Ln; dispose(sv);
  KProc.Act(-1); KChan.Reap(2);
  KProc.Act(1);
  if connect(cc, "/svc/t") then Out.String("connect gone?") else Out.String("connect gone: no") end;
  Out.Ln; dispose(cc);
  Out.String("signals "); Out.Int(KProc.Signals(), 0); Out.Ln
end Names;

begin
  Messages; Names
end XProcTest.
