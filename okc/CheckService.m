(*@ module: CheckService
    kind: lib
    purpose: Проверка интерфейса сервиса (PROCESSES.md, раздел 6.1, V-1): параметры и результаты
      экспортированных процедур -- переносимые значения фиксированного размера без линейных
      указателей и концов каналов; переменные сервис не экспортирует. Манифест (kind: deploy,
      раздел 8.1) экспортирует процедуру Build(d: Deploy.Plan), которую вызывает контроллер.
    note: Ограничение версии 0.4: открытые массивы, линейные указатели и концы каналов через
      сервис пока не передаются (PROCESSES.md, раздел 12).
*)
module CheckService;

import Ast, CheckCtx, CheckSystem, ModKind, Sem, TypeRel, Types;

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

(*@ purpose: У узла n имя s; если q # "" -- это NIdent с квалификатором q (Deploy.Plan),
      иначе у NIdent квалификатора нет.
    pre 20: (t # nil) & Ast.IsNode(t, n)
    modifies: -
    example: для Deploy.Plan, s = "Plan", q = "Deploy" -- true
*)
procedure Named(t: Ast.Tree; n: integer; s, q: array of char): boolean;
  var result: boolean; k, m: integer; name: array 32 of char;
begin
  assert((t # nil) & Ast.IsNode(t, n), 20);
  result := false; k := Ast.Str(t, n);
  if (k >= 0) & (Ast.StringLength(t, k) < len(name)) then
    Ast.GetString(t, k, name); result := name = s;
    m := Ast.NoNode;
    if Ast.Kind(t, n) = Ast.NIdent then m := Ast.Child(t, n, 0) end;
    if q = "" then result := result & (m = Ast.NoNode)
    else result := result & (m # Ast.NoNode) & (Ast.Kind(t, n) = Ast.NIdent)
    end;
    if result & (q # "") then result := Named(t, m, q, "") end
  end;
  return result
end Named;

(*@ purpose: Процедура p -- Build*(d: Deploy.Plan) без результата.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NProcDecl)
    modifies: -
    example: procedure Build*(d: Deploy.Plan) -- true
*)
procedure IsBuild(c: CheckCtx.Ctx; p: integer): boolean;
  var result: boolean; sig, n: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NProcDecl), 21);
  sig := Sem.TypeOf(c.sem, p); n := Ast.Child(c.tree, p, 0);
  result := Named(c.tree, p, "Build", "") & (Ast.Val(c.tree, p) = 1) & (sig >= 1)
    & (sig < Types.Count(c.types)) & (n # Ast.NoNode) & (n < p);
  if result then
    result := (Types.Kind(c.types, sig) = Types.KProc) & (Types.Base(c.types, sig) = Types.NoType)
      & (Types.MemberCount(c.types, sig) = 1) & (Ast.Kind(c.tree, n) = Ast.NParam)
      & (Ast.Val(c.tree, n) = 0)
  end;
  if result then result := Named(c.tree, Ast.Child(c.tree, n, 0), "Plan", "Deploy") end;
  return result
end IsBuild;

(*@ purpose: Манифест root экспортирует Build*(d: Deploy.Plan) (раздел 8.1).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule)
    modifies: c.diag^
    example: манифест без Build даёт ошибку D-1
*)
procedure Deploy(c: CheckCtx.Ctx; root: integer);
  var n: integer; found: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule), 21);
  found := false; n := Ast.Child(c.tree, root, 1);
  (*@ invariant -: found -- среди описаний до n есть Build
      variant: root - n
  *)
  while (n # Ast.NoNode) & (n < root) do
    if Ast.Kind(c.tree, n) = Ast.NProcDecl then found := found or IsBuild(c, n) end;
    n := Ast.Next(c.tree, n)
  end;
  if ~found then
    CheckCtx.Fail(c, root, "D-1: deploy module has no procedure Build*(d: Deploy.Plan)")
  end
end Deploy;

(*@ purpose: Отметить процедуру d (объект o) списка описаний first до проверки её тела:
      обработчик прерывания модуля system (CheckSystem.Mark, Y-4, Y-5).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, d) & (Ast.Kind(c.tree, d) = Ast.NProcDecl)
    modifies: c.syms^
    example: Mark(c, d, first, o) для procedure Tick с interrupt: IRQ 0
*)
procedure Mark*(c: CheckCtx.Ctx; d, first, o: integer);
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, d) & (Ast.Kind(c.tree, d) = Ast.NProcDecl), 21);
  CheckSystem.Mark(c, d, first, o)
end Mark;

(*@ purpose: Если модуль root -- сервис, проверить его интерфейс (V-1); если манифест --
      процедуру Build (D-1); клаузы symbol процедур (Y-2, CheckSystem).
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
  elsif ModKind.IsDeploy(c.tree, root) then Deploy(c, root)
  end;
  CheckSystem.Module(c, root)
end Module;

end CheckService.
