(*@ module: CheckProcDecl
    kind: lib
    purpose: Проверка заголовков процедур: сигнатура, объявление имени, сопоставление с
      опережающим описанием (procedure ^).
    note: Опережающее описание объявляет процедуру с Aux = Forward; полное описание того же
      имени в той же области должно иметь ту же сигнатуру и снимает отметку. Отметка,
      оставшаяся после всех описаний, -- процедура без тела.
*)
module CheckProcDecl;

import Ast, CheckCtx, CheckType, Sem, Symbols, TypeRel, Types;

const
  Forward* = 1;   (* Aux процедуры: описана только опережающе *)

(*@ purpose: Объект опережающе описанной процедуры с именем узла n в текущей области; NoObj,
      если такой нет.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: (result = Symbols.NoObj) or (result < Symbols.ObjCount(c.syms))
    modifies: c.names^
    example: после procedure ^ Expr(...) для полного описания Expr -- объект Expr
*)
procedure ForwardOf(c: CheckCtx.Ctx; n: integer): integer;
  var result, id: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := Symbols.NoObj;
  id := CheckCtx.NameId(c, n);
  if id >= 0 then result := Symbols.Find(c.syms, c.scope, id) end;
  if result = Symbols.NoObj then (* нет *)
  elsif (Symbols.Get(c.syms, result, Symbols.FKind) # Symbols.OProc)
      or (Symbols.Get(c.syms, result, Symbols.FAux) # Forward) then
    result := Symbols.NoObj
  end;
  assert((result = Symbols.NoObj) or (result < Symbols.ObjCount(c.syms)), 60);
  return result
end ForwardOf;

(*@ purpose: Проверить заголовок процедуры n (NProcDecl или NForward) и объявить её; результат --
      объект процедуры или NoObj (с сообщением об ошибке).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (Ast.Kind(c.tree, n) = Ast.NProcDecl) or (Ast.Kind(c.tree, n) = Ast.NForward)
    post 60: (result = Symbols.NoObj) or (result < Symbols.ObjCount(c.syms))
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^
    example: procedure P(x: integer): boolean -- объект P с сигнатурой (integer): boolean
*)
procedure Header*(c: CheckCtx.Ctx; n: integer): integer;
  var result, sig, prev: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((Ast.Kind(c.tree, n) = Ast.NProcDecl) or (Ast.Kind(c.tree, n) = Ast.NForward), 22);
  sig := CheckType.Signature(c, n, Ast.Child(c.tree, n, 0), Ast.Child(c.tree, n, 1));
  prev := Symbols.NoObj;
  if Ast.Kind(c.tree, n) = Ast.NProcDecl then prev := ForwardOf(c, n) end;
  if prev # Symbols.NoObj then
    result := prev;
    if (sig # Types.NoType) & (Symbols.Get(c.syms, prev, Symbols.FType) # Types.NoType) then
      if ~TypeRel.Same(c.types, sig, short(Symbols.Get(c.syms, prev, Symbols.FType))) then
        CheckCtx.Fail(c, n, "procedure differs from its forward declaration")
      end
    end;
    Symbols.Set(c.syms, prev, Symbols.FAux, 0);
    if Ast.Val(c.tree, n) = 1 then Symbols.Set(c.syms, prev, Symbols.FFlags, Symbols.Exported) end;
    Sem.Set(c.sem, n, short(Symbols.Get(c.syms, prev, Symbols.FType)), prev)
  else
    result := CheckCtx.Declare(c, n, Symbols.OProc, sig, Ast.Val(c.tree, n) = 1);
    if (result # Symbols.NoObj) & (Ast.Kind(c.tree, n) = Ast.NForward) then
      Symbols.Set(c.syms, result, Symbols.FAux, Forward)
    end
  end;
  assert((result = Symbols.NoObj) or (result < Symbols.ObjCount(c.syms)), 60);
  return result
end Header;

(*@ purpose: Сообщить об опережающих описаниях списка first, для которых не было полного.
    pre 20: c # nil
    pre 21: (first = Ast.NoNode) or Ast.IsNode(c.tree, first)
    modifies: c.diag^
    example: procedure ^ P без procedure P ... end P -- ошибка
*)
procedure Unfinished*(c: CheckCtx.Ctx; first: integer);
  var d, o: integer;
begin
  assert(c # nil, 20);
  assert((first = Ast.NoNode) or Ast.IsNode(c.tree, first), 21);
  d := first;
  (*@ invariant -: опережающие описания до d проверены
      variant: Ast.Count(c.tree) - d
  *)
  while d # Ast.NoNode do
    o := Sem.ObjOf(c.sem, d);
    if (Ast.Kind(c.tree, d) = Ast.NForward) & (o # Symbols.NoObj) then
      if Symbols.Get(c.syms, o, Symbols.FAux) = Forward then
        CheckCtx.Fail(c, d, "forward procedure is not defined")
      end
    end;
    d := Ast.Next(c.tree, d)
  end
end Unfinished;

end CheckProcDecl.
