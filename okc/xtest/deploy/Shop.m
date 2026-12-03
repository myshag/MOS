(*@ module: Shop
    kind: deploy
    purpose: Манифест из PROCESSES.md, раздел 8.1: сервис Store и программа Report.
*)
module Shop;

import Deploy;

(*@ purpose: План магазина.
    modifies: d^
*)
procedure Build*(d: Deploy.Plan);
  var store, report: Deploy.App;
begin
  store := Deploy.Service(d, "Store", 3);
  Deploy.Shards(store, 8); Deploy.Replicas(store, 3);
  Deploy.Zones(store, "a,b");
  Deploy.Grow(store, 100, 32);
  report := Deploy.Program(d, "Report", 1);
  Deploy.Instances(report, 20);
  Deploy.Bind(report, "/svc/Store", store);
  Deploy.Deadline(report, "/svc/Store", 200)
end Build;

end Shop.
