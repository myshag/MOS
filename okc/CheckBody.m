(*@ module: CheckBody
    kind: lib
    purpose: Проверка процедуры: область видимости с параметрами и локальными описаниями,
      затем операторы тела.
    note: Область процедуры -- дочерняя к области модуля (вложенных процедур нет, L-6). На
      время проверки тела c.scope и c.proc указывают на процедуру, после -- снова на модуль.
*)
module CheckBody;

import Ast, CheckCtx, CheckData, CheckStmt, Sem, Symbols, Types;

(*@ purpose: Объявить в текущей области параметр из узла p по сигнатуре sig.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NParam)
    pre 22: (sig >= 1) & (sig < Types.Count(c.types)) & (Types.Kind(c.types, sig) = Types.KProc)
    modifies: c.names^, c.syms^, c.sem^
    example: параметр var b: char становится объектом вида OVarParam
*)
procedure Param(c: CheckCtx.Ctx; p, sig: integer);
  var id, k, kind, ty, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NParam), 21);
  assert((sig >= 1) & (sig < Types.Count(c.types)) & (Types.Kind(c.types, sig) = Types.KProc), 22);
  id := CheckCtx.NameId(c, p);
  k := -1;
  if id >= 0 then k := Types.FindMember(c.types, sig, id) end;
  if (k >= 0) & (Symbols.ObjCount(c.syms) < Symbols.MaxObjects) then
    if Symbols.Find(c.syms, c.scope, id) = Symbols.NoObj then
      kind := Symbols.OParam;
      if Types.MemberFlag(c.types, sig, k) = 1 then kind := Symbols.OVarParam end;
      ty := Types.MemberType(c.types, sig, k);
      o := Symbols.Add(c.syms, c.scope, kind, id, ty);
      Sem.Set(c.sem, p, ty, o)
    end
  end
end Param;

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
  var sig, p, d: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NProcDecl), 21);
  assert((obj >= 1) & (obj < Symbols.ObjCount(c.syms)), 22);
  assert(c.scope = c.modScope, 23);
  if Symbols.ScopeCount(c.syms) >= Symbols.MaxScopes then CheckCtx.Fail(c, n, "too many scopes")
  else
    c.scope := Symbols.NewScope(c.syms, c.modScope); c.proc := obj;
    sig := short(Symbols.Get(c.syms, obj, Symbols.FType));
    p := Ast.Child(c.tree, n, 0);
    (*@ invariant -: параметры до p объявлены
        variant: Ast.Count(c.tree) - p
    *)
    while (p # Ast.NoNode) & (sig # Types.NoType) do Param(c, p, sig); p := Ast.Next(c.tree, p) end;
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
    c.scope := c.modScope; c.proc := Symbols.NoObj
  end;
  assert((c.scope = c.modScope) & (c.proc = Symbols.NoObj), 60)
end Proc;

end CheckBody.
