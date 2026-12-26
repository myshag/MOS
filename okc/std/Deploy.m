(*@ module: Deploy
    kind: io
    purpose: План развёртывания (PROCESSES.md, раздел 8): манифест (kind: deploy) строит его
      процедурами этого модуля в Build(d), а программа с корнем-манифестом печатает план
      строками, которые выполняет пускач (okcsys -plan): по строке на приложение --
      вид (service или program), образ, версия, затем пары "ключ значение".
    note: Печать -- единственный вывод; построение плана детерминировано (D-1).
*)
module Deploy;

import Out, Strings;

const
  MaxApps* = 32;     (* приложений в плане *)
  NameLen* = 64;     (* длина имени образа, имени сервиса и списка зон с 0X *)
  MaxLinks = 8;      (* привязок и сроков у приложения *)

type
  Name = array NameLen of char;
  Plan* = pointer to PlanDesc;
  App* = pointer to AppDesc;
  Link = record name: Name; target: App; ms: integer end;
  AppDesc = record
    service: boolean;
    image, zones: Name;
    version, instances, shards, replicas, queue, most, nlinks: integer;
    links: array MaxLinks of Link
  end;
  PlanDesc = record apps: array MaxApps of App; n: integer end;

(*@ purpose: Пустой план.
    post 60: (result # nil) & (result.n = 0)
    modifies: -
    example: d := New()
*)
procedure New*(): Plan;
  var result: Plan;
begin
  new(result); result.n := 0;
  assert((result # nil) & (result.n = 0), 60);
  return result
end New;

(*@ purpose: Добавить в план d приложение: образ image версии version, сервис или программа.
    pre 20: (d # nil) & (d.n < MaxApps)
    pre 21: (Strings.Length(image) > 0) & (Strings.Length(image) < NameLen) & (version >= 1)
    post 60: (result # nil) & (d.n >= 1) & (d.apps[d.n - 1] = result)
    modifies: d^
    example: Add(d, "Store", 3, true)
*)
procedure Add(d: Plan; image: array of char; version: integer; service: boolean): App;
  var result: App;
begin
  assert((d # nil) & (d.n < MaxApps), 20);
  assert((Strings.Length(image) > 0) & (Strings.Length(image) < NameLen) & (version >= 1), 21);
  new(result); result.service := service; copy(image, result.image); result.zones := "";
  result.version := version; result.instances := 1; result.shards := 1; result.replicas := 1;
  result.queue := 0; result.most := 0; result.nlinks := 0;
  d.apps[d.n] := result; inc(d.n);
  assert((result # nil) & (d.n >= 1) & (d.apps[d.n - 1] = result), 60);
  return result
end Add;

(*@ purpose: Сервис: образ image версии version; его имя -- /svc/image.
    pre 20: (d # nil) & (d.n < MaxApps)
    pre 21: (Strings.Length(image) > 0) & (Strings.Length(image) < NameLen) & (version >= 1)
    post 60: (result # nil) & result.service
    modifies: d^
    example: store := Service(d, "Store", 3)
*)
procedure Service*(d: Plan; image: array of char; version: integer): App;
  var result: App;
begin
  assert((d # nil) & (d.n < MaxApps), 20);
  assert((Strings.Length(image) > 0) & (Strings.Length(image) < NameLen) & (version >= 1), 21);
  result := Add(d, image, version, true);
  assert((result # nil) & result.service, 60);
  return result
end Service;

(*@ purpose: Программа: образ image версии version.
    pre 20: (d # nil) & (d.n < MaxApps)
    pre 21: (Strings.Length(image) > 0) & (Strings.Length(image) < NameLen) & (version >= 1)
    post 60: (result # nil) & ~result.service
    modifies: d^
    example: report := Program(d, "Report", 1)
*)
procedure Program*(d: Plan; image: array of char; version: integer): App;
  var result: App;
begin
  assert((d # nil) & (d.n < MaxApps), 20);
  assert((Strings.Length(image) > 0) & (Strings.Length(image) < NameLen) & (version >= 1), 21);
  result := Add(d, image, version, false);
  assert((result # nil) & ~result.service, 60);
  return result
end Program;

(*@ purpose: Число экземпляров приложения a.
    pre 20: (a # nil) & (n >= 1)
    modifies: a^
    example: Instances(report, 20)
*)
procedure Instances*(a: App; n: integer);
begin
  assert((a # nil) & (n >= 1), 20);
  a.instances := n
end Instances;

(*@ purpose: Число шардов сервиса a (D-4).
    pre 20: (a # nil) & a.service & (n >= 1)
    modifies: a^
    example: Shards(store, 8)
*)
procedure Shards*(a: App; n: integer);
begin
  assert((a # nil) & a.service & (n >= 1), 20);
  a.shards := n
end Shards;

(*@ purpose: Число реплик каждого шарда сервиса a (D-4).
    pre 20: (a # nil) & a.service & (n >= 1)
    modifies: a^
    example: Replicas(store, 3)
*)
procedure Replicas*(a: App; n: integer);
begin
  assert((a # nil) & a.service & (n >= 1), 20);
  a.replicas := n
end Replicas;

(*@ purpose: Зоны размещения приложения a (через запятую).
    pre 20: (a # nil) & (Strings.Length(zones) > 0) & (Strings.Length(zones) < NameLen)
    modifies: a^
    example: Zones(store, "a,b")
*)
procedure Zones*(a: App; zones: array of char);
begin
  assert((a # nil) & (Strings.Length(zones) > 0) & (Strings.Length(zones) < NameLen), 20);
  copy(zones, a.zones)
end Zones;

(*@ purpose: Рост сервиса a: очередь длиннее queue -- ещё шард, всего не больше most.
    pre 20: (a # nil) & a.service & (queue >= 1) & (most >= a.shards)
    modifies: a^
    example: Grow(store, 100, 32)
*)
procedure Grow*(a: App; queue, most: integer);
begin
  assert((a # nil) & a.service & (queue >= 1) & (most >= a.shards), 20);
  a.queue := queue; a.most := most
end Grow;

(*@ purpose: Связь приложения a: имя name, сервис target (или nil), срок ms (или 0).
    pre 20: (a # nil) & (a.nlinks < MaxLinks) & (ms >= 0)
    pre 21: (Strings.Length(name) > 0) & (Strings.Length(name) < NameLen)
    modifies: a^
    example: Link(report, "/svc/Store", store, 0)
*)
procedure AddLink(a: App; name: array of char; target: App; ms: integer);
begin
  assert((a # nil) & (a.nlinks < MaxLinks) & (ms >= 0), 20);
  assert((Strings.Length(name) > 0) & (Strings.Length(name) < NameLen), 21);
  copy(name, a.links[a.nlinks].name); a.links[a.nlinks].target := target;
  a.links[a.nlinks].ms := ms; inc(a.nlinks)
end AddLink;

(*@ purpose: Привязать имя name приложения a к сервису target (N-2).
    pre 20: (a # nil) & (target # nil) & target.service & (a.nlinks < MaxLinks)
    pre 21: (Strings.Length(name) > 0) & (Strings.Length(name) < NameLen)
    modifies: a^
    example: Bind(report, "/svc/Store", store)
*)
procedure Bind*(a: App; name: array of char; target: App);
begin
  assert((a # nil) & (target # nil) & target.service & (a.nlinks < MaxLinks), 20);
  assert((Strings.Length(name) > 0) & (Strings.Length(name) < NameLen), 21);
  AddLink(a, name, target, 0)
end Bind;

(*@ purpose: Срок ответа ms миллисекунд на запросы приложения a по имени name (затем
      errUnavailable).
    pre 20: (a # nil) & (ms >= 1) & (a.nlinks < MaxLinks)
    pre 21: (Strings.Length(name) > 0) & (Strings.Length(name) < NameLen)
    modifies: a^
    example: Deadline(report, "/svc/Store", 200)
*)
procedure Deadline*(a: App; name: array of char; ms: integer);
begin
  assert((a # nil) & (ms >= 1) & (a.nlinks < MaxLinks), 20);
  assert((Strings.Length(name) > 0) & (Strings.Length(name) < NameLen), 21);
  AddLink(a, name, nil, ms)
end Deadline;

(*@ purpose: Напечатать пару " ключ число", если число не равно def.
    modifies: io
*)
procedure Pair(key: array of char; n, def: integer);
begin
  if n # def then Out.Char(" "); Out.String(key); Out.Char(" "); Out.Int(n, 0) end
end Pair;

(*@ purpose: Напечатать строку плана приложения a.
    pre 20: a # nil
    modifies: io
    example: service Store 3 shards 8
*)
procedure Line(a: App);
  var i: integer;
begin
  assert(a # nil, 20);
  if a.service then Out.String("service ") else Out.String("program ") end;
  Out.String(a.image); Out.Char(" "); Out.Int(a.version, 0);
  Pair("instances", a.instances, 1); Pair("shards", a.shards, 1);
  Pair("replicas", a.replicas, 1);
  if a.zones # "" then Out.String(" zones "); Out.String(a.zones) end;
  if a.most > 0 then Pair("grow", a.queue, 0); Out.Char(" "); Out.Int(a.most, 0) end;
  for i := 0 to a.nlinks - 1 do
    if a.links[i].target # nil then
      Out.String(" bind "); Out.String(a.links[i].name); Out.Char(" ");
      Out.String(a.links[i].target.image)
    else
      Out.String(" deadline "); Out.String(a.links[i].name); Out.Char(" ");
      Out.Int(a.links[i].ms, 0)
    end
  end;
  Out.Ln
end Line;

(*@ purpose: Напечатать план d: по строке на приложение в порядке добавления.
    pre 20: d # nil
    modifies: io
    example: service Store 3 / program Report 1 instances 20 bind /svc/Store Store
*)
procedure Print*(d: Plan);
  var i: integer;
begin
  assert(d # nil, 20);
  for i := 0 to d.n - 1 do Line(d.apps[i]) end
end Print;

end Deploy.
