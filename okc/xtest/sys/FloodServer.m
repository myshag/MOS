(*@ module: FloodServer
    kind: test
    purpose: Служба /svc/sum: суммирует числа, пока клиент не закроет канал; два процесса
      работают одновременно, очередь канала заполняется (PROCESSES.md, шаг 3).
*)
module FloodServer;

import Out;

type
  Num = linear pointer to NumDesc;
  NumDesc = record v: integer end;
  Stream = contract
    client Num;
    rest Open: Num -> Open
  end;

var
  s: server of Stream;
  n: Num;
  sum, count: integer;

begin
  sum := 0; count := 0;
  if accept(s, "/svc/sum") then
    (*@ invariant -: n пуст; sum -- сумма count принятых чисел
        variant: число ещё не принятых чисел
    *)
    while receive(s, n) do sum := (sum + n.v) mod 1000000; inc(count); dispose(n) end
  end;
  Out.Int(count, 0); Out.Int(sum, 8); Out.Ln;
  dispose(n); dispose(s)
end FloodServer.
