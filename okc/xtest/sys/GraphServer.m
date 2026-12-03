(*@ module: GraphServer
    kind: test
    purpose: Служба /svc/graph: принимает граф блоков обменной кучи (списки, массив байт) и
      отвечает тем же графом, перевернув первый список и записав в n сумму -- через сеть
      граф кодируется по раскладкам и собирается заново (PROCESSES.md, N-4).
*)
module GraphServer;

type
  Line = linear pointer to LineDesc;
  LineDesc = record len: integer; next: Line end;
  Bytes = linear pointer to array of char;
  Req = linear pointer to BoxDesc;
  Rep = linear pointer to BoxDesc;
  BoxDesc = record a: array 3 of Line; b: Bytes; n: integer end;
  Proto = contract
    client Req;
    server Rep;
    rest Ready: Req -> Busy;
    Busy: Rep -> Ready
  end;

var
  sv: server of Proto;

(*@ purpose: Сумма длин списка l.
    modifies: -
*)
procedure Sum(var l: Line): integer;
  var result: integer;
begin
  result := 0;
  if l # nil then result := l.len + Sum(l.next) end;
  return result
end Sum;

(*@ purpose: Перевернуть список l.
    modifies: l
*)
procedure Reverse(var l: Line);
  var r, node: Line;
begin
  r := nil;
  (*@ invariant -: r -- перевёрнутое начало, l -- остаток
      variant: длина l
  *)
  while l # nil do node := l; l := node.next; node.next := r; r := node end;
  l := r
end Reverse;

(*@ purpose: Отвечать клиенту s, пока он не закроет канал.
    modifies: io
*)
procedure Serve(s: server of Proto);
  var req: Req; rep: Rep; i: integer;
begin
  (*@ invariant -: req и rep пусты
      variant: число запросов, которые клиент ещё пошлёт
  *)
  while receive(s, req) do
    new(rep); rep.n := len(req.b^);
    for i := 0 to 2 do rep.n := rep.n + Sum(req.a[i]); rep.a[i] := req.a[i] end;
    Reverse(rep.a[0]); rep.b := req.b; dispose(req); send(s, rep)
  end;
  dispose(req); dispose(s)
end Serve;

begin
  if accept(sv, "/svc/graph") then Serve(sv) end;
  dispose(sv)
end GraphServer.
