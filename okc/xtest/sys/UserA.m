(*@ module: UserA
    kind: main
    purpose: Клиент сервиса Store, работающий одновременно с другим клиентом: 200 раз пишет
      и читает свой ключ "a"; при расхождении -- код возврата 1 (V-8: запросы по одному).
*)
module UserA;

import Out, Store;

var
  err, v, i: integer;
  good: boolean;

begin
  good := true;
  for i := 1 to 200 do
    Store.Put("a", i, err); good := good & (err = Store.ok);
    Store.Get("a", v, err); good := good & (err = Store.ok) & (v = i)
  end;
  if ~good then halt(1) end;
  Out.String("A done"); Out.Ln
end UserA.
