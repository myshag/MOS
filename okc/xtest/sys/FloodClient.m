(*@ module: FloodClient
    kind: test
    purpose: Клиент службы /svc/sum: посылает 20000 чисел.
*)
module FloodClient;

type
  Num = linear pointer to NumDesc;
  NumDesc = record v: integer end;
  Stream = contract
    client Num;
    rest Open: Num -> Open
  end;

var
  c: client of Stream;
  n: Num;
  i: integer;

begin
  if connect(c, "/svc/sum") then
    for i := 1 to 20000 do new(n); n.v := i; send(c, n) end
  end;
  dispose(c)
end FloodClient.
