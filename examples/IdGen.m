(*@ module: IdGen
    kind: state
    purpose: Выдача уникальных возрастающих идентификаторов в пределах запуска.
    invariant 100: Valid
*)
module IdGen;

const
  MaxId* = 1000000;

var
  last: integer;   (* последний выданный идентификатор; 0 -- ещё не выдавали *)

(*@ purpose: Инвариант модуля: счётчик в допустимых пределах.
    modifies: -
*)
procedure Valid(): boolean;
begin
  return (last >= 0) & (last <= MaxId)
end Valid;

(*@ purpose: Сколько идентификаторов уже выдано.
    post 60: (result >= 0) & (result <= MaxId)
    modifies: -
    example: до первого Next: Issued() = 0
*)
procedure Issued*(): integer;
  var result: integer;
begin
  result := last;
  assert((result >= 0) & (result <= MaxId), 60);
  return result
end Issued;

(*@ purpose: Выдать следующий идентификатор.
    pre 20: Issued() < MaxId
    old oldIssued: Issued()
    post 60: id = oldIssued + 1
    post 61: Issued() = id
    modifies: state, id
    example: первый вызов Next(id): id = 1
*)
procedure Next*(var id: integer);
  var oldIssued: integer;
begin
  assert(Issued() < MaxId, 20);
  oldIssued := Issued();
  inc(last);
  id := last;
  assert(id = oldIssued + 1, 60);
  assert(Issued() = id, 61);
  assert(Valid(), 100)
end Next;

begin
  last := 0;
  assert(Valid(), 100)
end IdGen.
