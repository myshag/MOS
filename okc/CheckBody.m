(*@ module: CheckBody
    kind: lib
    purpose: Проверка процедуры: область видимости с параметрами и локальными описаниями,
      затем операторы тела и, если ошибок нет, владение линейными указателями (CheckLinear).
    note: Область процедуры -- дочерняя к области модуля (вложенных процедур нет, L-6). На
      время проверки тела c.scope и c.proc указывают на процедуру, после -- снова на модуль.
*)
module CheckBody;

import Ast, CheckCtx, CheckData, CheckLinear, CheckStmt, Symbols, Types;

(*@ purpose: Проверить процедуру n с объектом obj: параметры, локальные описания, тело.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NProcDecl)
    pre 22: (obj >= 1) & (obj < Symbols.ObjCount(c.syms))
    pre 23: c.scope = c.modScope
    post 60: (c.scope = c.modScope) & (c.proc = Symbols.NoObj)
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^, c^
    example: procedure P(x: integer); var y: integer; begin y := x end P -- без ошибок
*)
procedure Proc*(c: CheckCtx.Ctx; n, obj: integer);
  var sig, p, d, errors: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NProcDecl), 21);
  assert((obj >= 1) & (obj < Symbols.ObjCount(c.syms)), 22);
  assert(c.scope = c.modScope, 23);
  errors := CheckCtx.Errors(c);
  if Symbols.ScopeCount(c.syms) >= Symbols.MaxScopes then CheckCtx.Fail(c, n, "too many scopes")
  else
    c.scope := Symbols.NewScope(c.syms, c.modScope); c.proc := obj;
    sig := short(Symbols.Get(c.syms, obj, Symbols.FType));
    p := Ast.Child(c.tree, n, 0);
    (*@ invariant -: параметры до p объявлены
        variant: Ast.Count(c.tree) - p
    *)
    while (p # Ast.NoNode) & (sig # Types.NoType) do
      CheckData.Param(c, p, sig); p := Ast.Next(c.tree, p)
    end;
    d := Ast.Child(c.tree, n, 2);
    (*@ invariant -: локальные описания до d проверены
        variant: Ast.Count(c.tree) - d
    *)
    while d # Ast.NoNode do
      if Ast.Kind(c.tree, d) = Ast.NConstDecl then CheckData.Const(c, d)
      elsif Ast.Kind(c.tree, d) = Ast.NVarDecl then CheckData.Var(c, d)
      end;
      d := Ast.Next(c.tree, d)
    end;
    CheckStmt.Seq(c, n, Ast.Child(c.tree, n, 3));
    if CheckCtx.Errors(c) = errors then CheckLinear.Proc(c, n) end;
    c.scope := c.modScope; c.proc := Symbols.NoObj
  end;
  assert((c.scope = c.modScope) & (c.proc = Symbols.NoObj), 60)
end Proc;

(*@ purpose: Проверить операторы тела модуля root и, если ошибок нет, X-5 (CheckLinear).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule)
    pre 22: c.scope = c.modScope
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^, c^
    example: begin x := 1 end M. -- без ошибок
*)
procedure Module*(c: CheckCtx.Ctx; root: integer);
  var errors: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule), 21);
  assert(c.scope = c.modScope, 22);
  errors := CheckCtx.Errors(c);
  CheckStmt.Seq(c, root, Ast.Child(c.tree, root, 2));
  if CheckCtx.Errors(c) = errors then CheckLinear.Body(c, root) end
end Module;

end CheckBody.
