(*@ module: Restart
    kind: deploy
    purpose: Сервис Store и его клиент: упавший сервис контроллер запускает заново (D-2).
*)
module Restart;

import Deploy;

(*@ purpose: План: сервис Store и программа StoreClient, привязанная к нему.
    modifies: d^
*)
procedure Build*(d: Deploy.Plan);
  var store, user: Deploy.App;
begin
  store := Deploy.Service(d, "Store", 1);
  user := Deploy.Program(d, "StoreClient", 1);
  Deploy.Bind(user, "/svc/Store", store)
end Build;

end Restart.
