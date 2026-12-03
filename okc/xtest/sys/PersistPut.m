(*@ module: PersistPut
    kind: main
    purpose: Первый запуск системы Persist: кладёт в сервис Store две пары; после выхода
      сервис сохраняет свои переменные (V-11).
*)
module PersistPut;

import Out, Store;

var
  err, e2: integer;

begin
  Store.Put("x", 7, err); Store.Put("y", 8, e2);
  Out.String("put "); Out.Int(err + e2, 0); Out.Ln
end PersistPut.
