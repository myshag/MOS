(*@ module: LintNames
    kind: lib
    purpose: Проверка правил описаний и имён по дереву модуля: L-12, L-16, L-18.
    note: L-12: разделы описаний идут в порядке const, type, var, процедуры; раздел не
      повторяется (проверяется по порядку описаний модуля и каждой процедуры). L-16: имя
      параметра или локального описания не совпадает с именем уровня модуля, импортом или
      стандартным идентификатором. L-18: модули, типы, процедуры, константы начинаются с
      заглавной буквы, переменные, параметры и поля -- со строчной; исключение -- константы
      ok и errXxx. Каждое нарушение -- одна ошибка, текст начинается с номера правила.
*)
module LintNames;

import Ast, Diag;

const
  NameBuf = 64;   (* размер буфера имени; более длинные имена не сравниваются *)

(*@ purpose: Записать имя узла n в s; false, если у узла нет имени или оно длиннее буфера.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    modifies: s
    example: для описания константы N результат true и s = "N"
*)
procedure Name*(t: Ast.Tree; n: integer; var s: array of char): boolean;
  var result: boolean; k: integer;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  s[0] := 0X;
  k := Ast.Str(t, n);
  result := (k >= 0) & (Ast.StringLength(t, k) < len(s));
  if result then Ast.GetString(t, k, s) end;
  return result
end Name;

(*@ purpose: Проверить, что имя начинается с заглавной буквы.
    modifies: -
    example: IsUpper("Abc") -- true
*)
procedure IsUpper(s: array of char): boolean;
begin
  return (s[0] >= "A") & (s[0] <= "Z")
end IsUpper;

(*@ purpose: Проверить, что имя начинается со строчной буквы.
    modifies: -
    example: IsLower("abc") -- true
*)
procedure IsLower(s: array of char): boolean;
begin
  return (s[0] >= "a") & (s[0] <= "z")
end IsLower;

(*@ purpose: Проверить, что имя s -- код ошибки: ok или err с заглавной буквой следом.
    modifies: -
    example: IsErrCode("errRange") -- true, IsErrCode("error") -- false
*)
procedure IsErrCode(s: array of char): boolean;
begin
  return (s = "ok") or ((s[0] = "e") & (s[1] = "r") & (s[2] = "r") & (s[3] >= "A") & (s[3] <= "Z"))
end IsErrCode;

(*@ purpose: Проверить L-18 для узлов всего дерева.
    pre 20: (t # nil) & (d # nil)
    modifies: d^
    example: переменная Count даёт ошибку L-18
*)
procedure CheckCase(t: Ast.Tree; d: Diag.List);
  var n, k: integer; s: array NameBuf of char;
begin
  assert((t # nil) & (d # nil), 20);
  n := 1;
  (*@ invariant -: проверены узлы с номерами меньше n
      variant: Ast.Count(t) - n
  *)
  while n < Ast.Count(t) do
    k := Ast.Kind(t, n);
    if ((k = Ast.NModule) or (k = Ast.NConstDecl) or (k = Ast.NTypeDecl) or (k = Ast.NProcDecl)
        or (k = Ast.NForward)) & Name(t, n, s) then
      if ~IsUpper(s) & ~((k = Ast.NConstDecl) & IsErrCode(s)) then
        Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
          "L-18: name must start with an uppercase letter")
      end
    elsif ((k = Ast.NVarDecl) or (k = Ast.NParam) or (k = Ast.NField)) & Name(t, n, s) then
      if ~IsLower(s) then
        Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
          "L-18: name must start with a lowercase letter")
      end
    end;
    inc(n)
  end
end CheckCase;

(*@ purpose: Номер раздела описания вида kind: const 1, type 2, var 3, процедура 4, иначе 0.
    post 60: (result >= 0) & (result <= 4)
    modifies: -
    example: Rank(Ast.NVarDecl) = 3
*)
procedure Rank(kind: integer): integer;
  var result: integer;
begin
  if kind = Ast.NConstDecl then result := 1
  elsif kind = Ast.NTypeDecl then result := 2
  elsif kind = Ast.NVarDecl then result := 3
  elsif (kind = Ast.NProcDecl) or (kind = Ast.NForward) then result := 4
  else result := 0
  end;
  assert((result >= 0) & (result <= 4), 60);
  return result
end Rank;

(*@ purpose: Проверить L-12 для списка описаний с первым узлом first.
    pre 20: (t # nil) & (d # nil)
    pre 21: (first = Ast.NoNode) or Ast.IsNode(t, first)
    modifies: d^
    example: var, затем const даёт ошибку L-12
*)
procedure CheckOrder(t: Ast.Tree; first: integer; d: Diag.List);
  var n, top, r: integer; seen: set;
begin
  assert((t # nil) & (d # nil), 20);
  assert((first = Ast.NoNode) or Ast.IsNode(t, first), 21);
  top := 0; n := first; seen := {};
  (*@ invariant -: top -- наибольший номер раздела среди описаний до n; seen -- начатые разделы
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    r := Rank(Ast.Kind(t, n));
    if r = 0 then (* аннотация *)
    elsif r < top then
      Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
        "L-12: declaration is out of section order")
    elsif (r < 4) & (Ast.EndLine(t, n) = 1) & (r in seen) then
      Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n), "L-12: section appears more than once")
    else
      top := r;
      if (r < 4) & (Ast.EndLine(t, n) = 1) then incl(seen, r) end
    end;
    n := Ast.Next(t, n)
  end
end CheckOrder;

(*@ purpose: Проверить, что s -- стандартный идентификатор языка или встроенный.
    modifies: -
    example: IsStandard("len") -- true
*)
procedure IsStandard(s: array of char): boolean;
begin
  return (s = "abs") or (s = "accept") or (s = "ash") or (s = "assert") or (s = "boolean")
    or (s = "byte") or (s = "cap") or (s = "channel") or (s = "char") or (s = "chr")
    or (s = "closed") or (s = "connect") or (s = "copy") or (s = "dec") or (s = "dispose")
    or (s = "entier") or (s = "excl") or (s = "false") or (s = "halt") or (s = "inc")
    or (s = "incl") or (s = "integer") or (s = "len") or (s = "long") or (s = "longint")
    or (s = "longreal") or (s = "lsh") or (s = "max") or (s = "min") or (s = "new")
    or (s = "nil") or (s = "odd") or (s = "ord") or (s = "real") or (s = "receive")
    or (s = "rot") or (s = "send") or (s = "set") or (s = "short") or (s = "shortint")
    or (s = "size") or (s = "true") or (s = "wait")
end IsStandard;

(*@ purpose: Проверить, что имя s совпадает с именем уровня модуля root: описанием или импортом.
    pre 20: (t # nil) & Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: -
    example: для модуля с константой N и s = "N" результат true
*)
procedure IsModuleLevel(t: Ast.Tree; root: integer; s: array of char): boolean;
  var result: boolean; n, slot: integer; x: array NameBuf of char;
begin
  assert((t # nil) & Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 20);
  result := false;
  slot := 0;
  (*@ invariant -: result -- имя найдено среди импортов (slot 0) или описаний (slot 1)
      variant: 2 - slot
  *)
  while (slot < 2) & ~result do
    n := Ast.Child(t, root, slot);
    (*@ invariant -: result -- имя найдено среди узлов списка до n
        variant: Ast.Count(t) - n
    *)
    while (n # Ast.NoNode) & ~result do
      if (Ast.Kind(t, n) # Ast.NAnnot) & Name(t, n, x) & (x = s) then result := true end;
      n := Ast.Next(t, n)
    end;
    inc(slot)
  end;
  return result
end IsModuleLevel;

(*@ purpose: Проверить L-16 для имени узла n (параметр или локальное описание).
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, n) & Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: параметр с именем len даёт ошибку L-16
*)
procedure CheckLocal(t: Ast.Tree; root, n: integer; d: Diag.List);
  var s: array NameBuf of char;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, n) & Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  if Name(t, n, s) then
    if IsStandard(s) then
      Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
        "L-16: local name is a standard identifier")
    elsif IsModuleLevel(t, root, s) then
      Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
        "L-16: local name hides a module-level name")
    end
  end
end CheckLocal;

(*@ purpose: Проверить L-16 для параметров и локальных описаний процедуры proc, L-12 для
      её локальных описаний.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    pre 22: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: локальная var, названная как константа модуля, даёт ошибку L-16
*)
procedure CheckProc(t: Ast.Tree; root, proc: integer; d: Diag.List);
  var n: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 22);
  n := Ast.Child(t, proc, 0);
  (*@ invariant -: проверены параметры до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    CheckLocal(t, root, n, d);
    n := Ast.Next(t, n)
  end;
  n := Ast.Child(t, proc, 2);
  CheckOrder(t, n, d);
  (*@ invariant -: проверены локальные описания до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    if Rank(Ast.Kind(t, n)) > 0 then CheckLocal(t, root, n, d) end;
    n := Ast.Next(t, n)
  end
end CheckProc;

(*@ purpose: Проверить L-12, L-16 и L-18 для модуля с корнем root.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: переменная Count даёт ошибку L-18
*)
procedure Check*(t: Ast.Tree; root: integer; d: Diag.List);
  var n: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  CheckCase(t, d);
  CheckOrder(t, Ast.Child(t, root, 1), d);
  n := Ast.Child(t, root, 1);
  (*@ invariant -: проверены процедуры среди описаний до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    if Ast.Kind(t, n) = Ast.NProcDecl then CheckProc(t, root, n, d) end;
    n := Ast.Next(t, n)
  end
end Check;

end LintNames.
