(*@ module: CheckBuiltin
    kind: lib
    purpose: Проверка вызовов встроенных процедур и функций по типам проверенных аргументов.
    note: Типы аргументов берёт из Sem, поэтому аргументы вызова проверены до Check; аргумент-тип
      (max(integer)) имеет объект вида OType. Результат Check -- тип значения (>= 1), NoResult для
      собственно процедуры или 0 при ошибке (о ней уже сообщено). Константы max и min типов,
      chr и ord от констант записываются в Sem как значения узла вызова.
*)
module CheckBuiltin;

import Ast, CheckChan, CheckCtx, CheckFunc, CheckProc, Predef, Types;

const
  NoResult* = -1;    (* вызов собственно процедуры: значения нет *)

(*@ purpose: Проверить вызов встроенной id по уже проверенным аргументам вызова n: тип значения
      функции, NoResult для процедуры, 0 при ошибке.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (id >= Predef.BAssert) & (id <= Predef.MaxBuiltin)
    post 60: (result >= NoResult) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: Check для inc(i) даёт NoResult
*)
procedure Check*(c: CheckCtx.Ctx; n, id: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((id >= Predef.BAssert) & (id <= Predef.MaxBuiltin), 22);
  if CheckChan.IsChan(id) then
    if ~CheckChan.Check(c, n, id) then result := Types.NoType
    elsif CheckChan.IsFunc(id) then result := Types.TBool
    else result := NoResult
    end
  elsif id >= Predef.BAbs then result := CheckFunc.Func(c, n, id)
  elsif CheckProc.Proc(c, n, id) then result := NoResult
  else result := Types.NoType
  end;
  assert((result >= NoResult) & (result < Types.Count(c.types)), 60);
  return result
end Check;

end CheckBuiltin.
