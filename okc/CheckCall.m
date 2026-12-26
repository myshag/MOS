(*@ module: CheckCall
    kind: lib
    purpose: Завершение проверки вызова: аргументы против сигнатуры или встроенная процедура.
    note: Callee и аргументы вызова уже проверены CheckExpr. Результат Finish -- тип значения,
      NoResult для процедуры, 0 при ошибке (о ней уже сообщено).
*)
module CheckCall;

import Ast, CheckBuiltin, CheckCtx, CheckSig, Sem, Symbols, Types;

const
  NoResult* = CheckBuiltin.NoResult;


(*@ purpose: Проверить вызов n, у которого callee имеет тип ct, а аргументы проверены.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (ct >= 0) & (ct < Types.Count(c.types))
    post 60: (result >= NoResult) & (result < Types.Count(c.types))
    modifies: c.diag^, c.sem^
    example: Finish для inc(i) даёт NoResult, для len(a) -- integer
*)
procedure Finish*(c: CheckCtx.Ctx; n, ct: integer): integer;
  var result, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (ct >= 0) & (ct < Types.Count(c.types)), 21);
  result := Types.NoType;
  o := Sem.ObjOf(c.sem, Ast.Child(c.tree, n, 0));
  if (o # Symbols.NoObj) & (Symbols.Get(c.syms, o, Symbols.FKind) = Symbols.OBuiltin) then
    result := CheckBuiltin.Check(c, n, short(Symbols.Get(c.syms, o, Symbols.FAux)));
    if (result > Types.NoType) & (Ast.Kind(c.tree, n) = Ast.NCall) then
      Sem.SetType(c.sem, n, result)
    end
  elsif ct # Types.NoType then
    if Types.Kind(c.types, ct) # Types.KProc then CheckCtx.Fail(c, n, "procedure expected")
    else
      CheckSig.Args(c, n, ct);
      result := Types.Base(c.types, ct);
      if result = Types.NoType then result := NoResult
      elsif Ast.Kind(c.tree, n) = Ast.NCall then Sem.SetType(c.sem, n, result)
      end
    end
  elsif o # Symbols.NoObj then CheckCtx.Fail(c, n, "procedure expected")
  end;
  assert((result >= NoResult) & (result < Types.Count(c.types)), 60);
  return result
end Finish;

end CheckCall.
