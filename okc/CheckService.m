(*@ module: CheckService
    kind: lib
    purpose: Проверка интерфейса сервиса (PROCESSES.md, раздел 6.1, V-1): параметры и результаты
      экспортированных процедур -- переносимые значения фиксированного размера без линейных
      указателей и концов каналов; переменные сервис не экспортирует.
    note: Ограничение версии 0.4: открытые массивы, линейные указатели и концы каналов через
      сервис пока не передаются (PROCESSES.md, раздел 12).
*)
module CheckService;

import Ast, CheckCtx, ModKind, Sem, TypeRel, Types;

(*@ purpose: Значение типа t можно передать через сервис копией.
    pre 20: c # nil
    modifies: -
    example: для array 32 of char -- true, для array of char -- false
*)
procedure Flat(c: CheckCtx.Ctx; t: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  result := (t >= 1) & (t < Types.Count(c.types));
  if result then
    result := TypeRel.Transferable(c.types, t) & ~TypeRel.IsLinear(c.types, t)
      & ~((Types.Kind(c.types, t) = Types.KArray) & (Types.Len(c.types, t) = Types.Open))
      & (Types.Kind(c.types, t) # Types.TString) & (Types.Kind(c.types, t) # Types.TNil)
  end;
  return result
end Flat;

(*@ purpose: Проверить параметры и результат экспортированной процедуры p (V-1).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NProcDecl)
    modifies: c.diag^
    example: procedure Put*(p: Node; var err: integer) с обычным указателем Node -- ошибка
*)
procedure Proc(c: CheckCtx.Ctx; p: integer);
  var sig, n, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NProcDecl), 21);
  sig := Sem.TypeOf(c.sem, p);
  if (sig >= 1) & (sig < Types.Count(c.types)) & (Types.Kind(c.types, sig) = Types.KProc) then
    if (Types.Base(c.types, sig) # Types.NoType) & ~Flat(c, Types.Base(c.types, sig)) then
      CheckCtx.Fail(c, p, "V-1: service procedure result cannot be passed by copy")
    end;
    n := Ast.Child(c.tree, p, 0); k := 0;
    (*@ invariant -: параметры 0 .. k - 1 (узлы до n) проверены
        variant: p - n
    *)
    while (n # Ast.NoNode) & (n < p) do
      if Ast.Kind(c.tree, n) # Ast.NParam then (* не параметр *)
      elsif (k < Types.MemberCount(c.types, sig)) & ~Flat(c, Types.MemberType(c.types, sig, k))
          then
        CheckCtx.Fail(c, n, "V-1: service parameter cannot be passed by copy"); inc(k)
      else inc(k)
      end;
      n := Ast.Next(c.tree, n)
    end
  end
end Proc;

(*@ purpose: Если модуль root -- сервис, проверить его интерфейс (V-1).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule)
    modifies: c.diag^
    example: сервис с экспортированной переменной даёт ошибку V-1
*)
procedure Module*(c: CheckCtx.Ctx; root: integer);
  var n: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule), 21);
  if ModKind.IsService(c.tree, root) then
    n := Ast.Child(c.tree, root, 1);
    (*@ invariant -: описания до n проверены
        variant: root - n
    *)
    while (n # Ast.NoNode) & (n < root) do
      if Ast.Val(c.tree, n) # 1 then (* не экспортировано *)
      elsif Ast.Kind(c.tree, n) = Ast.NVarDecl then
        CheckCtx.Fail(c, n, "V-1: service exports a variable")
      elsif Ast.Kind(c.tree, n) = Ast.NProcDecl then Proc(c, n)
      end;
      n := Ast.Next(c.tree, n)
    end
  end
end Module;

end CheckService.
