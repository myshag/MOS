(*@ module: CheckChan
    kind: lib
    purpose: Проверка операций каналов channel, send, receive, closed, connect, accept
      (K-8 .. K-13).
    note: Аргументы вызова уже проверены (типы -- в Sem). Конец канала -- всегда переменная:
      операции его не переносят. Узел n -- вызов или альтернатива select: аргументы в слоте 1.
      Сторона конца (Types.Client, Types.Server) совпадает с флагом сообщений этой стороны
      (Types.MClient, Types.MServer). Переносы сообщений и пустоту мест проверяет CheckLinear.
*)
module CheckChan;

import Ast, CheckAccess, CheckArg, CheckCtx, Predef, TypeRel, Types;

const
  Any = -1;   (* сторона конца не важна *)

(*@ purpose: Операция id -- операция каналов.
    modifies: -
    example: IsChan(Predef.BSend) = true, IsChan(Predef.BNew) = false
*)
procedure IsChan*(id: integer): boolean;
  var result: boolean;
begin
  result := (id = Predef.BChannel) or (id = Predef.BSend) or (id >= Predef.BReceive)
    & (id <= Predef.BAccept);
  return result
end IsChan;

(*@ purpose: Операция id -- функция (receive, closed, connect, accept).
    modifies: -
    example: IsFunc(Predef.BReceive) = true, IsFunc(Predef.BSend) = false
*)
procedure IsFunc*(id: integer): boolean;
  var result: boolean;
begin
  result := (id >= Predef.BReceive) & (id <= Predef.BAccept);
  return result
end IsFunc;

(*@ purpose: Аргумент a -- переменная-конец канала стороны side (Any -- любой): тип конца или
      0 с ошибкой.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, a) & (side >= Any) & (side <= Types.Server)
    post 60: (result = Types.NoType) or (Types.Kind(c.types, result) = Types.KEndpoint)
    modifies: c.diag^
    example: для переменной типа client of P и side = Types.Client -- её тип
*)
procedure End(c: CheckCtx.Ctx; a, side: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, a) & (side >= Any) & (side <= Types.Server), 21);
  result := CheckArg.TypeAt(c, a);
  if result = Types.NoType then (* ошибка уже сообщена *)
  elsif Types.Kind(c.types, result) # Types.KEndpoint then
    CheckCtx.Fail(c, a, "channel end expected"); result := Types.NoType
  elsif (side = Types.Client) & (Types.Len(c.types, result) # side) then
    CheckCtx.Fail(c, a, "client end expected"); result := Types.NoType
  elsif (side = Types.Server) & (Types.Len(c.types, result) # side) then
    CheckCtx.Fail(c, a, "server end expected"); result := Types.NoType
  elsif ~CheckAccess.IsVariable(c, a) then
    CheckCtx.Fail(c, a, "variable expected"); result := Types.NoType
  end;
  assert((result = Types.NoType) or (Types.Kind(c.types, result) = Types.KEndpoint), 60);
  return result
end End;

(*@ purpose: Проверить channel(c, s) (K-8): клиентский и серверный концы одного контракта.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: c.diag^
    example: channel(cl, sv) для cl: client of P, sv: server of P
*)
procedure Channel(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean; ce, se: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := CheckArg.Arity(c, n, 2, 2);
  if result then
    ce := End(c, CheckArg.Arg(c, n, 0), Types.Client);
    se := End(c, CheckArg.Arg(c, n, 1), Types.Server);
    result := (ce # Types.NoType) & (se # Types.NoType);
    if result & (Types.Base(c.types, ce) # Types.Base(c.types, se)) then
      CheckCtx.Fail(c, n, "channel ends of different contracts"); result := false
    end
  end;
  return result
end Channel;

(*@ purpose: Проверить send(e, m) (K-11) или receive(e, m) (K-12): m -- сообщение контракта,
      которое шлёт (send) или получает (receive) сторона конца e; у receive m -- переменная.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: c.diag^
    example: send(cl, req) для client GetReq
*)
procedure Message(c: CheckCtx.Ctx; n: integer; isSend: boolean): boolean;
  var result: boolean; e, m, side: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := CheckArg.Arity(c, n, 2, 2);
  if result then
    e := End(c, CheckArg.Arg(c, n, 0), Any);
    m := CheckArg.TypeAt(c, CheckArg.Arg(c, n, 1));
    result := (e # Types.NoType) & (m # Types.NoType);
    if result then
      side := TypeRel.Sender(c.types, Types.Base(c.types, e), m);
      if isSend & (side # Types.Len(c.types, e)) then
        CheckCtx.Fail(c, CheckArg.Arg(c, n, 1), "message is not sent by this side");
        result := false
      elsif ~isSend & ((side < 0) or (side = Types.Len(c.types, e))) then
        CheckCtx.Fail(c, CheckArg.Arg(c, n, 1), "message is not received by this side");
        result := false
      elsif ~isSend & ~CheckAccess.IsVariable(c, CheckArg.Arg(c, n, 1)) then
        CheckCtx.Fail(c, CheckArg.Arg(c, n, 1), "variable expected"); result := false
      end
    end
  end;
  return result
end Message;

(*@ purpose: Проверить connect(c, name) (K-9) или accept(s, name) (K-10): конец стороны side
      и имя -- строка или массив знаков.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & ((side = Types.Client) or (side = Types.Server))
    modifies: c.diag^
    example: connect(cl, "store")
*)
procedure Bind(c: CheckCtx.Ctx; n, side: integer): boolean;
  var result: boolean; t: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & ((side = Types.Client) or (side = Types.Server)), 21);
  result := CheckArg.Arity(c, n, 2, 2);
  if result then
    result := End(c, CheckArg.Arg(c, n, 0), side) # Types.NoType;
    t := CheckArg.TypeAt(c, CheckArg.Arg(c, n, 1));
    if t = Types.NoType then result := false
    elsif (Types.Kind(c.types, t) # Types.TString) & ~TypeRel.IsCharArray(c.types, t) then
      CheckCtx.Fail(c, CheckArg.Arg(c, n, 1), "string expected"); result := false
    end
  end;
  return result
end Bind;

(*@ purpose: Проверить операцию каналов id в вызове или альтернативе select n.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & IsChan(id)
    modifies: c.diag^
    example: Check(c, n, Predef.BClosed) для closed(e)
*)
procedure Check*(c: CheckCtx.Ctx; n, id: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & IsChan(id), 21);
  if id = Predef.BChannel then result := Channel(c, n)
  elsif id = Predef.BSend then result := Message(c, n, true)
  elsif id = Predef.BReceive then result := Message(c, n, false)
  elsif id = Predef.BClosed then
    result := CheckArg.Arity(c, n, 1, 1) & (End(c, CheckArg.Arg(c, n, 0), Any) # Types.NoType)
  elsif id = Predef.BConnect then result := Bind(c, n, Types.Client)
  else result := Bind(c, n, Types.Server)
  end;
  return result
end Check;

end CheckChan.
