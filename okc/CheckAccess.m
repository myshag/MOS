(*@ module: CheckAccess
    kind: lib
    purpose: Определить, обозначает ли узел переменную, которой можно присвоить.
    note: Переменная -- идентификатор объекта вида var или параметр, выбор поля, индекс или
      разыменование от переменной; обращение через указатель всегда переменная. Переменная
      другого модуля (M.x, например Args.argc) доступна только для чтения. Типы и объекты
      узлов берутся из Sem, поэтому основа n должна быть уже проверена.
*)
module CheckAccess;

import Ast, CheckCtx, Sem, Symbols, Types;

(*@ purpose: Узел n -- обозначение переменной (в него можно присваивать и передавать как var).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    variant: n
    modifies: -
    example: для идентификатора локальной переменной результат true, для константы false
*)
procedure IsVariable*(c: CheckCtx.Ctx; n: integer): boolean;
  var result: boolean; k, base, o, bt: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  k := Ast.Kind(c.tree, n);
  o := Sem.ObjOf(c.sem, n);
  result := false;
  if (o # Symbols.NoObj) & (k = Ast.NSelect) then (* переменная другого модуля: только чтение *)
  elsif o # Symbols.NoObj then
    k := short(Symbols.Get(c.syms, o, Symbols.FKind));
    result := (k = Symbols.OVar) or (k = Symbols.OParam) or (k = Symbols.OVarParam)
  elsif k = Ast.NDeref then result := true
  elsif (k = Ast.NSelect) or (k = Ast.NIndex) then
    base := Ast.Child(c.tree, n, 0);
    bt := Sem.TypeOf(c.sem, base);
    if (base # Ast.NoNode) & (bt # Types.NoType) then
      result := (Types.Kind(c.types, bt) = Types.KPointer) or IsVariable(c, base)
    end
  end;
  return result
end IsVariable;

end CheckAccess.
