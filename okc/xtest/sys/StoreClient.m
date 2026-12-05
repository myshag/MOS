(*@ module: StoreClient
    kind: main
    purpose: Клиент сервиса Store: вызовы через заглушку; отказ сервиса -- errUnavailable
      (PROCESSES.md, раздел 6.3).
*)
module StoreClient;

import Out, Store;

var
  err, v, q, i: integer;
  key: Store.Key;

(*@ purpose: Напечатать имя операции s и код ошибки err.
    modifies: io
*)
procedure Show(s: array of char; e: integer);
begin
  Out.String(s); Out.String(": "); Out.Int(e, 0); Out.Ln
end Show;

begin
  Store.Put("one", 1, err); Show("put one", err);
  Store.Put("two", 2, err); Show("put two", err);
  v := -1; Store.Get("two", v, err); Show("get two", err); Out.Int(v, 0); Out.Ln;
  v := -1; Store.Get("three", v, err); Show("get three", err); Out.Int(v, 0); Out.Ln;
  key := "k0";
  for i := 0 to 2 do key[1] := chr(ord("0") + i); Store.Put(key, i, err); Show(key, err) end;
  Out.String("count "); Out.Int(Store.Count(err), 0); Out.Ln;
  Store.Div(7, q, err); Show("div 7", err); Out.Int(q, 0); Out.Ln;
  q := -1; Store.Div(0, q, err); Show("div 0", err); Out.Int(q, 0); Out.Ln;
  Store.Get("one", v, err); Show("get one", err)
end StoreClient.
