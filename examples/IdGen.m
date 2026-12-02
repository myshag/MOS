(*@ module: IdGen
    kind: state
    purpose: Выдача уникальных возрастающих идентификаторов в пределах запуска.
    invariant 100: Valid
*)
MODULE IdGen;

CONST
  MaxId* = 1000000;

VAR
  last: INTEGER;   (* последний выданный идентификатор; 0 -- ещё не выдавали *)

(*@ purpose: Инвариант модуля: счётчик в допустимых пределах.
    modifies: -
*)
PROCEDURE Valid(): BOOLEAN;
BEGIN
  RETURN (last >= 0) & (last <= MaxId)
END Valid;

(*@ purpose: Сколько идентификаторов уже выдано.
    post 60: (result >= 0) & (result <= MaxId)
    modifies: -
    example: до первого Next: Issued() = 0
*)
PROCEDURE Issued*(): INTEGER;
  VAR result: INTEGER;
BEGIN
  result := last;
  ASSERT((result >= 0) & (result <= MaxId), 60);
  RETURN result
END Issued;

(*@ purpose: Выдать следующий идентификатор.
    pre 20: Issued() < MaxId
    old oldIssued: Issued()
    post 60: id = oldIssued + 1
    post 61: Issued() = id
    modifies: state, id
    example: первый вызов Next(id): id = 1
*)
PROCEDURE Next*(VAR id: INTEGER);
  VAR oldIssued: INTEGER;
BEGIN
  ASSERT(Issued() < MaxId, 20);
  oldIssued := Issued();
  INC(last);
  id := last;
  ASSERT(id = oldIssued + 1, 60);
  ASSERT(Issued() = id, 61);
  ASSERT(Valid(), 100)
END Next;

BEGIN
  last := 0;
  ASSERT(Valid(), 100)
END IdGen.
