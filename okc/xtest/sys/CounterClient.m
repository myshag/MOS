(*@ module: CounterClient
    kind: main
    purpose: Клиент сервиса Counter, который на ходу заменяют версией 2 (D-5): первый
      запрос выполняет версия 1; клиент прибавляет 1..100 и спрашивает версию, пока не
      ответит версия 2, -- сумма не теряется, разговор не рвётся.
*)
module CounterClient;

import Out, Counter;

const
  Tries = 100000000;

var
  err, v, i, n: integer;

begin
  v := Counter.Version(err);
  Out.String("version "); Out.Int(v, 0); Out.Ln;
  for i := 1 to 100 do Counter.Add(i, err) end;
  n := 0;
  (*@ invariant -: n запросов версии ответила версия 1
      variant: Tries - n
  *)
  while (v # 2) & (n < Tries) do v := Counter.Version(err); inc(n) end;
  Out.String("version "); Out.Int(v, 0); Out.String(" total "); Out.Int(Counter.Total(err), 0);
  Out.Ln;
  Counter.Add(1, err);
  Out.String("total "); Out.Int(Counter.Total(err), 0); Out.String(" err "); Out.Int(err, 0);
  Out.Ln
end CounterClient.
