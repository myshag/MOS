(*@ module: CheckDecl
    kind: lib
    purpose: Семантическая проверка модуля целиком: импорт, описания, процедуры, тело модуля,
      регистрация модуля в реестре.
    note: Описания проверяются по порядку текста (L-12: const, type, var, процедуры); раздел
      типов -- целиком при первом описании типа (три прохода CheckTypeDecl). Процедура видна с
      места своего описания (L-7); опережающее описание делает её видимой раньше.
*)
module CheckDecl;

import Ast, CheckBody, CheckCtx, CheckData, CheckProcDecl, CheckService, CheckTypeDecl;

(*@ purpose: Проверить описание d списка описаний модуля first; types -- раздел типов уже
      проверен (обновляется).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, d) & Ast.IsNode(c.tree, first)
    pre 22: c.scope = c.modScope
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^, c^, types
    example: описание var x: integer объявляет переменную модуля
*)
procedure Decl(c: CheckCtx.Ctx; d, first: integer; var types: boolean);
  var k, o: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, d) & Ast.IsNode(c.tree, first), 21);
  assert(c.scope = c.modScope, 22);
  k := Ast.Kind(c.tree, d);
  if k = Ast.NConstDecl then CheckData.Const(c, d)
  elsif (k = Ast.NTypeDecl) & ~types then CheckTypeDecl.Section(c, first); types := true
  elsif k = Ast.NVarDecl then CheckData.Var(c, d)
  elsif (k = Ast.NProcDecl) or (k = Ast.NForward) then
    o := CheckProcDecl.Header(c, d);
    if (k = Ast.NProcDecl) & (o > 0) then CheckService.Mark(c, d, first, o); CheckBody.Proc(c, d, o)
    end
  end
end Decl;

(*@ purpose: Проверить модуль root: импорт по реестру registry, описания, процедуры, тело,
      интерфейс сервиса; затем добавить модуль в реестр.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule)
    pre 22: (registry >= 1) & (c.scope = c.modScope)
    modifies: c.diag^, c.names^, c.types^, c.syms^, c.sem^, c^
    example: Module(c, root, reg) для модуля без ошибок не добавляет диагностик
*)
procedure Module*(c: CheckCtx.Ctx; root, registry: integer);
  var n: integer; types: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule), 21);
  assert((registry >= 1) & (c.scope = c.modScope), 22);
  n := Ast.Child(c.tree, root, 0);
  (*@ invariant -: импорт до n проверен
      variant: Ast.Count(c.tree) - n
  *)
  while n # Ast.NoNode do
    if Ast.Kind(c.tree, n) = Ast.NImport then CheckData.Import(c, n, registry) end;
    n := Ast.Next(c.tree, n)
  end;
  n := Ast.Child(c.tree, root, 1); types := false;
  (*@ invariant -: описания до n проверены
      variant: Ast.Count(c.tree) - n
  *)
  while n # Ast.NoNode do
    Decl(c, n, Ast.Child(c.tree, root, 1), types); n := Ast.Next(c.tree, n)
  end;
  CheckProcDecl.Unfinished(c, Ast.Child(c.tree, root, 1));
  CheckBody.Module(c, root);
  CheckService.Module(c, root);
  CheckData.Register(c, root, registry)
end Module;

end CheckDecl.
