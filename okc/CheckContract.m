(*@ module: CheckContract
    kind: lib
    purpose: Разрешение контрактов и типов концов каналов (PROCESSES.md, разделы 4.1, 4.2).
    note: Контракт строится в пуле Types (раскладка членов -- в Types): сначала сообщения, затем
      состояния, за каждым -- его переходы. Проверяются K-5 (сообщение -- линейный указатель,
      указано ровно у одной стороны), K-6 (переходы ведут в описанные состояния по сообщениям
      контракта, из состояния шлёт одна сторона, сообщение в состоянии не повторяется) и
      проверяемая часть K-7 (в состоянии покоя шлёт клиент). Ошибки контракта не отменяют
      его тип: результат -- контракт, 0 только при переполнении пула.
*)
module CheckContract;

import Ast, CheckAtom, CheckCtx, TypeRel, Types;

const
  MaxStates = 64;   (* наибольшее число состояний контракта *)

(*@ purpose: Длина списка узлов, начинающегося с first.
    pre 20: c # nil
    post 60: result >= 0
    modifies: -
    example: для списка из двух переходов -- 2
*)
procedure Length(c: CheckCtx.Ctx; first: integer): integer;
  var result, n: integer;
begin
  assert(c # nil, 20);
  result := 0; n := first;
  (*@ invariant -: result -- число узлов списка до n
      variant: Ast.Count(c.tree) - n
  *)
  while n # Ast.NoNode do inc(result); n := Ast.Next(c.tree, n) end;
  assert(result >= 0, 60);
  return result
end Length;

(*@ purpose: Число членов контракта n: сообщения, состояния и переходы.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NContractType)
    post 60: result >= 0
    modifies: -
    example: для контракта из 2 сообщений и 2 состояний по переходу -- 6
*)
procedure Size(c: CheckCtx.Ctx; n: integer): integer;
  var result, m, s: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NContractType), 21);
  result := Length(c, Ast.Child(c.tree, n, 0));
  s := Ast.Child(c.tree, n, 1);
  (*@ invariant -: учтены состояния до s
      variant: Ast.Count(c.tree) - s
  *)
  while s # Ast.NoNode do
    m := Length(c, Ast.Child(c.tree, s, 0));
    result := result + 1 + m;
    s := Ast.Next(c.tree, s)
  end;
  assert(result >= 0, 60);
  return result
end Size;

(*@ purpose: Проверить сообщение m (K-5) и добавить его в контракт ct.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, m) & (Ast.Kind(c.tree, m) = Ast.NMessage)
    pre 22: (ct >= 1) & (ct < Types.Count(c.types)) & (Types.Kind(c.types, ct) = Types.KContract)
    pre 23: Types.CanMake(c.types, 1)
    modifies: c.diag^, c.names^, c.sem^, c.types^
    example: client GetReq с линейным указателем GetReq добавляет член с флагом MClient
*)
procedure Message(c: CheckCtx.Ctx; ct, m: integer);
  var ty, id: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, m) & (Ast.Kind(c.tree, m) = Ast.NMessage), 21);
  assert((ct >= 1) & (ct < Types.Count(c.types)) & (Types.Kind(c.types, ct) = Types.KContract),
    22);
  assert(Types.CanMake(c.types, 1), 23);
  ty := CheckAtom.TypeName(c, Ast.Child(c.tree, m, 0));
  if ty = Types.NoType then (* ошибка уже сообщена *)
  elsif (Types.Kind(c.types, ty) # Types.KPointer) or ~TypeRel.IsLinearPtr(c.types, ty) then
    CheckCtx.Fail(c, m, "message must be a linear pointer type")
  elsif TypeRel.Sender(c.types, ct, ty) >= 0 then CheckCtx.Fail(c, m, "message is listed twice")
  else
    id := CheckCtx.NameId(c, Ast.Child(c.tree, m, 0));
    if id < 0 then id := 0 end;
    Types.AddMember(c.types, ct, id, ty, short(Ast.Val(c.tree, m)))
  end
end Message;

(*@ purpose: Записать в names номера имён состояний контракта n; результат -- их число или -1
      с ошибкой, если состояний больше len(names). Повтор имени -- ошибка.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NContractType)
    post 60: (result >= -1) & (result <= len(names))
    modifies: c.diag^, c.names^, names
    example: для состояний Ready, Busy результат 2
*)
procedure States(c: CheckCtx.Ctx; n: integer; var names: array of integer): integer;
  var result, s, id, i: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NContractType), 21);
  result := 0; s := Ast.Child(c.tree, n, 1);
  (*@ invariant -: names[0 .. result) -- имена состояний до s
      variant: Ast.Count(c.tree) - s
  *)
  while (s # Ast.NoNode) & (result >= 0) do
    id := CheckCtx.NameId(c, s); i := 0;
    (*@ invariant -: names[0 .. i) # id
        variant: result - i
    *)
    while (i < result) & (names[i] # id) do inc(i) end;
    if i < result then CheckCtx.Fail(c, s, "state is declared twice")
    elsif result = len(names) then CheckCtx.Fail(c, s, "too many states"); result := -1
    else names[result] := id; inc(result)
    end;
    s := Ast.Next(c.tree, s)
  end;
  assert((result >= -1) & (result <= len(names)), 60);
  return result
end States;

(*@ purpose: Проверить переход tr (K-6) и добавить его в контракт ct к последнему состоянию;
      side -- сторона, шлющая из этого состояния (-1, пока не известна).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, tr) & (Ast.Kind(c.tree, tr) = Ast.NTransition)
    pre 22: (ct >= 1) & (ct < Types.Count(c.types)) & (Types.Kind(c.types, ct) = Types.KContract)
    pre 23: Types.CanMake(c.types, 1) & (count >= 0) & (count <= len(names))
    pre 24: Types.MemberCount(c.types, ct) > 0
    modifies: c.diag^, c.names^, c.sem^, c.types^, side
    example: GetReq -> Busy добавляет член MTrans с именем -- номером Busy
*)
procedure Transition(c: CheckCtx.Ctx; ct, tr: integer; names: array of integer; count: integer;
    var side: integer);
  var ty, id, i, s: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, tr) & (Ast.Kind(c.tree, tr) = Ast.NTransition), 21);
  assert((ct >= 1) & (ct < Types.Count(c.types)) & (Types.Kind(c.types, ct) = Types.KContract),
    22);
  assert(Types.CanMake(c.types, 1) & (count >= 0) & (count <= len(names)), 23);
  assert(Types.MemberCount(c.types, ct) > 0, 24);
  ty := CheckAtom.TypeName(c, Ast.Child(c.tree, tr, 0));
  id := CheckCtx.NameId(c, tr); i := 0;
  (*@ invariant -: names[0 .. i) # id
      variant: count - i
  *)
  while (i < count) & (names[i] # id) do inc(i) end;
  s := Types.MemberCount(c.types, ct) - 1;
  (*@ invariant -: переходы s + 1 .. последнего состояния идут по сообщениям, отличным от ty
      variant: s
  *)
  while (Types.MemberFlag(c.types, ct, s) = Types.MTrans) & (Types.MemberType(c.types, ct, s) # ty)
      do
    dec(s)
  end;
  if ty = Types.NoType then (* ошибка уже сообщена *)
  elsif TypeRel.Sender(c.types, ct, ty) < 0 then
    CheckCtx.Fail(c, tr, "message is not in the contract")
  elsif i = count then CheckCtx.Fail(c, tr, "unknown state")
  elsif Types.MemberFlag(c.types, ct, s) = Types.MTrans then
    CheckCtx.Fail(c, tr, "message repeats in a state")
  elsif (side >= 0) & (side # TypeRel.Sender(c.types, ct, ty)) then
    CheckCtx.Fail(c, tr, "both sides send in one state")
  else
    side := TypeRel.Sender(c.types, ct, ty);
    Types.AddMember(c.types, ct, i, ty, Types.MTrans)
  end
end Transition;

(*@ purpose: Добавить в контракт ct состояние s и его переходы; в состоянии покоя шлёт клиент.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, s) & (Ast.Kind(c.tree, s) = Ast.NState)
    pre 22: (ct >= 1) & (ct < Types.Count(c.types)) & (Types.Kind(c.types, ct) = Types.KContract)
    pre 23: Types.CanMake(c.types, 1 + Length(c, Ast.Child(c.tree, s, 0)))
    pre 24: (count >= 0) & (count <= len(names))
    modifies: c.diag^, c.names^, c.sem^, c.types^
    example: rest Ready: GetReq -> Busy добавляет член MRest и один переход
*)
procedure State(c: CheckCtx.Ctx; ct, s: integer; names: array of integer; count: integer);
  var side, tr, id: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, s) & (Ast.Kind(c.tree, s) = Ast.NState), 21);
  assert((ct >= 1) & (ct < Types.Count(c.types)) & (Types.Kind(c.types, ct) = Types.KContract),
    22);
  assert(Types.CanMake(c.types, 1 + Length(c, Ast.Child(c.tree, s, 0))), 23);
  assert((count >= 0) & (count <= len(names)), 24);
  id := CheckCtx.NameId(c, s);
  if id < 0 then id := 0 end;
  Types.AddMember(c.types, ct, id, ct, Types.MState + short(Ast.Val(c.tree, s)));
  side := -1; tr := Ast.Child(c.tree, s, 0);
  (*@ invariant -: переходы до tr проверены и добавлены
      variant: Ast.Count(c.tree) - tr
  *)
  while tr # Ast.NoNode do
    Transition(c, ct, tr, names, count, side);
    tr := Ast.Next(c.tree, tr)
  end;
  if (Ast.Val(c.tree, s) = 1) & (side = Types.MServer) then
    CheckCtx.Fail(c, s, "server sends in a rest state")
  end
end State;

(*@ purpose: Разрешить контракт n: новый тип вида KContract или 0 с ошибкой.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NContractType)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.sem^, c.types^
    example: для StoreProto из PROCESSES.md -- контракт из 2 сообщений и 2 состояний
*)
procedure Contract*(c: CheckCtx.Ctx; n: integer): integer;
  var result, count, m: integer; names: array MaxStates of integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NContractType), 21);
  result := Types.NoType;
  if ~Types.CanMake(c.types, Size(c, n)) then CheckCtx.Fail(c, n, "too many types")
  else
    result := Types.Make(c.types, Types.KContract, Types.NoType, 0);
    m := Ast.Child(c.tree, n, 0);
    (*@ invariant -: сообщения до m проверены
        variant: Ast.Count(c.tree) - m
    *)
    while m # Ast.NoNode do Message(c, result, m); m := Ast.Next(c.tree, m) end;
    count := States(c, n, names);
    m := Ast.Child(c.tree, n, 1);
    (*@ invariant -: состояния до m добавлены
        variant: Ast.Count(c.tree) - m
    *)
    while (count >= 0) & (m # Ast.NoNode) do
      State(c, result, m, names, count); m := Ast.Next(c.tree, m)
    end
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Contract;

(*@ purpose: Разрешить тип конца канала n (client of P или server of P): новый тип вида
      KEndpoint с базой -- контрактом и длиной -- стороной, или 0 с ошибкой.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NEndpointType)
    post 60: (result >= 0) & (result < Types.Count(c.types))
    modifies: c.diag^, c.names^, c.sem^, c.types^
    example: для client of StoreProto -- KEndpoint с длиной Types.Client
*)
procedure Endpoint*(c: CheckCtx.Ctx; n: integer): integer;
  var result, base: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NEndpointType), 21);
  result := Types.NoType;
  base := Ast.Child(c.tree, n, 0);
  if Ast.Kind(c.tree, base) = Ast.NIdent then base := CheckAtom.TypeName(c, base)
  else CheckCtx.Fail(c, base, "contract name expected"); base := Types.NoType
  end;
  if base = Types.NoType then (* ошибка уже сообщена *)
  elsif Types.Kind(c.types, base) # Types.KContract then
    CheckCtx.Fail(c, n, "contract expected")
  elsif ~Types.CanMake(c.types, 0) then CheckCtx.Fail(c, n, "too many types")
  else result := Types.Make(c.types, Types.KEndpoint, base, short(Ast.Val(c.tree, n)))
  end;
  assert((result >= 0) & (result < Types.Count(c.types)), 60);
  return result
end Endpoint;

end CheckContract.
