(*@ module: UserB
    kind: main
    purpose: Клиент сервиса Store, работающий одновременно с другим клиентом: 200 раз пишет
      и читает свой ключ "b"; при расхождении -- код возврата 1, иначе ничего не печатает
      (V-8: запросы по одному).
*)
module UserB;

import Store;

var
  err, v, i: integer;
  good: boolean;

begin
  good := true;
  for i := 1 to 200 do
    Store.Put("b", i, err); good := good & (err = Store.ok);
    Store.Get("b", v, err); good := good & (err = Store.ok) & (v = i)
  end;
  if ~good then halt(1) end
end UserB.
