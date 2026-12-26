(*@ module: PersistGet
    kind: main
    purpose: Второй запуск системы Persist: сервис Store поднят заново и восстановил
      переменные (V-11) -- обе пары на месте.
*)
module PersistGet;

import Out, Store;

var
  err, x, y, c: integer;

begin
  c := Store.Count(err);
  Store.Get("x", x, err); Store.Get("y", y, err);
  Out.String("count "); Out.Int(c, 0); Out.String(" x "); Out.Int(x, 0);
  Out.String(" y "); Out.Int(y, 0); Out.String(" err "); Out.Int(err, 0); Out.Ln
end PersistGet.
