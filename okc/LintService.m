(*@ module: LintService
    kind: lib
    purpose: Правила линтера для модулей kind service (PROCESSES.md, раздел 6): V-2, V-3, V-10.
    note: V-2: последний параметр экспортированной процедуры -- var err: integer, модуль
      экспортирует константу errUnavailable. V-3: у модуля есть клауза invariant и процедура
      Valid. V-10: в модуле нет spawn. Узнаётся по именам: lint не знает типов.
*)
module LintService;

import Annot, Ast, Diag, LintContract;

const
  NameBuf = 32;   (* проверяемые имена короче *)

(*@ purpose: Строка имени узла n равна s.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    modifies: -
    example: для параметра err и s = "err" -- true
*)
procedure NameIs(t: Ast.Tree; n: integer; s: array of char): boolean;
  var result: boolean; name: array NameBuf of char; k: integer;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  result := false;
  k := Ast.Str(t, n);
  if (k >= 0) & (Ast.StringLength(t, k) < len(name)) then
    Ast.GetString(t, k, name);
    result := name = s
  end;
  return result
end NameIs;

(*@ purpose: Проверить V-2 для экспортированной процедуры p: последний параметр --
      var err: integer.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, p) & (Ast.Kind(t, p) = Ast.NProcDecl)
    modifies: d^
    example: procedure Get*(key: Key) даёт ошибку V-2
*)
procedure CheckErr(t: Ast.Tree; p: integer; d: Diag.List);
  var n, last, ty: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, p) & (Ast.Kind(t, p) = Ast.NProcDecl), 21);
  last := Ast.NoNode; n := Ast.Child(t, p, 0);
  (*@ invariant -: last -- последний параметр среди узлов списка до n
      variant: p - n
  *)
  while (n # Ast.NoNode) & (n < p) do
    if Ast.Kind(t, n) = Ast.NParam then last := n end;
    n := Ast.Next(t, n)
  end;
  ty := Ast.NoNode;
  if last # Ast.NoNode then ty := Ast.Child(t, last, 0) end;
  if (last = Ast.NoNode) or (Ast.Val(t, last) # 1) or ~NameIs(t, last, "err")
      or (ty = Ast.NoNode) or (Ast.Kind(t, ty) # Ast.NIdent) or (Ast.Child(t, ty, 0) # Ast.NoNode)
      or ~NameIs(t, ty, "integer") then
    Diag.Add(d, Diag.Error, Ast.Line(t, p), Ast.Col(t, p),
      "V-2: last parameter of a service procedure must be var err: integer")
  end
end CheckErr;

(*@ purpose: Проверить описания модуля root: V-2 (процедуры и errUnavailable) и V-3
      (процедура Valid).
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: сервис без процедуры Valid даёт ошибку V-3
*)
procedure CheckDecls(t: Ast.Tree; root: integer; d: Diag.List);
  var n: integer; unavailable, valid: boolean;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  unavailable := false; valid := false;
  n := Ast.Child(t, root, 1);
  (*@ invariant -: unavailable и valid -- найдены ли errUnavailable и Valid до n
      variant: root - n
  *)
  while (n # Ast.NoNode) & (n < root) do
    if (Ast.Kind(t, n) = Ast.NConstDecl) & (Ast.Val(t, n) = 1) & NameIs(t, n, "errUnavailable")
        then unavailable := true
    elsif Ast.Kind(t, n) = Ast.NProcDecl then
      if NameIs(t, n, "Valid") then valid := true end;
      if Ast.Val(t, n) = 1 then CheckErr(t, n, d) end
    end;
    n := Ast.Next(t, n)
  end;
  if ~unavailable then
    Diag.Add(d, Diag.Error, Ast.Line(t, root), Ast.Col(t, root),
      "V-2: service does not export the constant errUnavailable")
  end;
  if ~valid then
    Diag.Add(d, Diag.Error, Ast.Line(t, root), Ast.Col(t, root),
      "V-3: service has no procedure Valid")
  end
end CheckDecls;

(*@ purpose: Проверить правила сервиса для модуля root вида kind: V-2, V-3, V-10.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: модуль kind service со spawn даёт ошибку V-10
*)
procedure Check*(t: Ast.Tree; root: integer; kind: array of char; d: Diag.List);
  var n, h: integer; a: Annot.Annotation;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  if kind = "service" then
    CheckDecls(t, root, d);
    h := Ast.Child(t, root, 3);
    if h # Ast.NoNode then
      a := LintContract.ParseAnnot(t, h, Diag.New());
      if Annot.Find(a, Annot.KInvariant, 0) < 0 then
        Diag.Add(d, Diag.Error, Ast.Line(t, h), Ast.Col(t, h),
          "V-3: service header has no invariant clause")
      end
    end;
    (*@ invariant -: ошибка V-10 выдана для каждого spawn среди узлов до n
        variant: Ast.Count(t) - n
    *)
    for n := 1 to Ast.Count(t) - 1 do
      if Ast.Kind(t, n) = Ast.NSpawn then
        Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n), "V-10: spawn in a service")
      end
    end
  end
end Check;

end LintService.
