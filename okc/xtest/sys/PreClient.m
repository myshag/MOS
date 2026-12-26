(*@ module: PreClient
    kind: main
    purpose: Клиент сервиса Store нарушает предусловие Put (V-6): ловушка в процессе клиента
      с местом предусловия, а сервис продолжает обслуживать других.
*)
module PreClient;

import Store;

var
  err: integer;

begin
  Store.Put("p", 1, err);
  Store.Put("p", -1, err)
end PreClient.
