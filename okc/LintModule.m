(*@ module: LintModule
    kind: lib
    purpose: Проверка правил уровня модуля по дереву: M-1, M-3, M-6, M-7, L-9, L-10, L-11;
      K-16 и K-17 -- в LintTask.
    note: M-1: заголовок с module, kind (lib adt state io main test task service deploy system) и
      purpose; имя в module совпадает с именем модуля. M-3: в lib, adt, task и deploy нет var
      уровня модуля. M-6: стандартные модули по виду -- чистые Math MathL Strings Conv Bit;
      внешние In Out Err Files Args Random Timer; lib adt state deploy берут только чистые,
      test -- чистые и Out, io main task service system -- любые; Machine -- только system
      (Y-1, docs/KERNEL.md); SYSTEM запрещён везде. Модули программы здесь не проверяются,
      их виды известны только программе. M-7: не более 7 импортов, кроме модулей test.
      L-9: экспортированная переменная. L-10: shortint и size.
      L-11: halt вне main. Каждое нарушение -- одна ошибка, текст начинается с номера правила.
*)
module LintModule;

import Annot, Ast, Diag, LintContract, LintService, LintTask, Scan;

const
  Buf = Scan.MaxLexeme;   (* размер буфера текста аннотации *)
  NameBuf = 64;           (* размер буфера имени *)
  MaxImports = 7;
  ClassProgram = 0; ClassPure = 1; ClassExternal = 2; ClassForbidden = 3; ClassMachine = 4;

(*@ purpose: Сравнить имя узла n (его строку) со строкой s.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    modifies: -
    example: для узла ident halt и s = "halt" результат true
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

(*@ purpose: Класс стандартного модуля name: чистый, внешний, запрещённый или модуль программы.
    post 60: (result >= ClassProgram) & (result <= ClassMachine)
    modifies: -
    example: Strings -- ClassPure, Out -- ClassExternal, SYSTEM -- ClassForbidden
*)
procedure StdClass(name: array of char): integer;
  var result: integer;
begin
  result := ClassProgram;
  if (name = "Math") or (name = "MathL") or (name = "Strings") or (name = "Conv")
      or (name = "Bit") then
    result := ClassPure
  elsif (name = "In") or (name = "Out") or (name = "Err") or (name = "Files")
      or (name = "Args") or (name = "Random") or (name = "Timer") then
    result := ClassExternal
  elsif name = "SYSTEM" then
    result := ClassForbidden
  elsif name = "Machine" then
    result := ClassMachine
  end;
  assert((result >= ClassProgram) & (result <= ClassMachine), 60);
  return result
end StdClass;

(*@ purpose: Текст клаузы path -- имя сервиса: "/", затем знаки a..z, 0..9, "/", ".", "-", "_"
      (не меньше одного), короче 64 знаков (V-15).
    modifies: -
    example: Named("/dev/net") -- истина; Named("dev net") -- ложь
*)
procedure Named(text: array of char): boolean;
  var result: boolean; k: integer; c: char;
begin
  result := (len(text) > 1) & (text[0] = "/") & (text[1] # 0X); k := 1;
  (*@ invariant -: знаки text[1..k) годятся
      variant: len(text) - k
  *)
  while result & (k < len(text)) & (text[k] # 0X) do
    c := text[k];
    result := (c >= "a") & (c <= "z") or (c >= "0") & (c <= "9") or (c = "/") or (c = ".")
      or (c = "-") or (c = "_");
    inc(k)
  end;
  result := result & (k < 64);
  return result
end Named;

(*@ purpose: Проверить клаузу path заголовка a (V-15): только у сервиса, текст -- имя (Named).
    pre 20: (a # nil) & (d # nil)
    modifies: d^
    example: path: /dev/net у модуля kind lib даёт ошибку V-15
*)
procedure CheckPath(a: Annot.Annotation; kind: array of char; d: Diag.List);
  var i: integer; text: array Buf of char;
begin
  assert((a # nil) & (d # nil), 20);
  i := Annot.Find(a, Annot.KPath, 0);
  if (i >= 0) & (kind # "service") then
    Diag.Add(d, Diag.Error, Annot.Line(a, i), Annot.Col(a, i),
      "V-15: path clause outside a service module")
  elsif i >= 0 then
    text[0] := 0X;
    if Annot.TextLength(a, i) < len(text) then Annot.GetText(a, i, text) end;
    if ~Named(text) then
      Diag.Add(d, Diag.Error, Annot.Line(a, i), Annot.Col(a, i), "V-15: bad service path")
    end
  end
end CheckPath;

(*@ purpose: Проверить заголовок (M-1); в kind записать вид модуля или пустую строку.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: kind, d^
    example: заголовок без purpose даёт ошибку M-1
*)
procedure CheckHeader(t: Ast.Tree; root: integer; d: Diag.List; var kind: array of char);
  var a: Annot.Annotation; h, i: integer; text: array Buf of char;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  kind[0] := 0X;
  h := Ast.Child(t, root, 3);
  if h = Ast.NoNode then
    Diag.Add(d, Diag.Error, Ast.Line(t, root), Ast.Col(t, root), "M-1: module has no header")
  else
    a := LintContract.ParseAnnot(t, h, d);
    i := Annot.Find(a, Annot.KModule, 0);
    if i < 0 then
      Diag.Add(d, Diag.Error, Ast.Line(t, h), Ast.Col(t, h), "M-1: header has no module clause")
    else
      Annot.GetText(a, i, text);
      if ~NameIs(t, root, text) then
        Diag.Add(d, Diag.Error, Annot.Line(a, i), Annot.Col(a, i),
          "M-1: header module name differs from module name")
      end
    end;
    i := Annot.Find(a, Annot.KKind, 0);
    if i < 0 then
      Diag.Add(d, Diag.Error, Ast.Line(t, h), Ast.Col(t, h), "M-1: header has no kind clause")
    else
      Annot.GetText(a, i, text);
      if (text = "lib") or (text = "adt") or (text = "state") or (text = "io")
          or (text = "main") or (text = "test") or (text = "task") or (text = "service")
          or (text = "deploy") or (text = "system") then
        copy(text, kind)
      else
        Diag.Add(d, Diag.Error, Annot.Line(a, i), Annot.Col(a, i), "M-1: unknown module kind")
      end
    end;
    if Annot.Find(a, Annot.KPurpose, 0) < 0 then
      Diag.Add(d, Diag.Error, Ast.Line(t, h), Ast.Col(t, h), "M-1: header has no purpose clause")
    end;
    CheckPath(a, kind, d)
  end
end CheckHeader;

(*@ purpose: Проверить, что модуль вида lib, adt, task или deploy не имеет var уровня модуля
      (M-3).
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: модуль kind lib с var x: integer даёт ошибку M-3
*)
procedure CheckVars(t: Ast.Tree; root: integer; kind: array of char; d: Diag.List);
  var n: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  if (kind = "lib") or (kind = "adt") or (kind = "task") or (kind = "deploy") then
    n := Ast.Child(t, root, 1);
    (*@ invariant -: ошибка выдана для каждой var среди описаний до n
        variant: Ast.Count(t) - n
    *)
    while n # Ast.NoNode do
      if Ast.Kind(t, n) = Ast.NVarDecl then
        Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
          "M-3: module of kind lib, adt, task or deploy has a module variable")
      end;
      n := Ast.Next(t, n)
    end
  end
end CheckVars;

(*@ purpose: Проверить, допустим ли стандартный модуль name для вида kind (M-6).
    modifies: -
    example: kind = "lib", name = "Out" -- false
*)
procedure Allowed(kind, name: array of char): boolean;
  var result: boolean; c: integer;
begin
  c := StdClass(name);
  if c = ClassForbidden then result := false
  elsif c = ClassMachine then result := kind = "system"
  elsif c = ClassProgram then result := true
  elsif (kind = "io") or (kind = "main") or (kind = "task") or (kind = "service")
      or (kind = "system") or (kind = "") then
    result := true
  elsif kind = "test" then result := (c = ClassPure) or (name = "Out")
  else result := c = ClassPure
  end;
  return result
end Allowed;

(*@ purpose: Проверить импорты: M-6 для стандартных модулей, M-7 для их числа.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: восемь импортов дают ошибку M-7
*)
procedure CheckImports(t: Ast.Tree; root: integer; kind: array of char; d: Diag.List);
  var n, count: integer; name: array NameBuf of char;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  count := 0;
  n := Ast.Child(t, root, 0);
  (*@ invariant -: count -- число импортов до n; M-6 проверен для них
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    inc(count);
    if (Ast.Str(t, n) >= 0) & (Ast.StringLength(t, Ast.Str(t, n)) < len(name)) then
      Ast.GetString(t, Ast.Str(t, n), name);
      if ~Allowed(kind, name) then
        Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
          "M-6: module is not allowed for this kind")
      end
    end;
    if (count = MaxImports + 1) & (kind # "test") then
      Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n), "M-7: more than 7 imports")
    end;
    n := Ast.Next(t, n)
  end
end CheckImports;

(*@ purpose: Проверить узлы всего дерева: L-9 экспорт переменной, L-10 shortint и size,
      L-11 halt вне main.
    pre 20: (t # nil) & (d # nil)
    modifies: d^
    example: вызов halt(1) в модуле kind lib даёт ошибку L-11
*)
procedure CheckNodes(t: Ast.Tree; kind: array of char; d: Diag.List);
  var n, k, c: integer;
begin
  assert((t # nil) & (d # nil), 20);
  n := 1;
  (*@ invariant -: проверены узлы с номерами меньше n
      variant: Ast.Count(t) - n
  *)
  while n < Ast.Count(t) do
    k := Ast.Kind(t, n);
    if (k = Ast.NVarDecl) & (Ast.Val(t, n) = 1) then
      Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n), "L-9: exported variable")
    elsif (k = Ast.NIdent) & (NameIs(t, n, "shortint") or NameIs(t, n, "size")) then
      Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n), "L-10: shortint or size")
    elsif (k = Ast.NCallStmt) & (kind # "main") then
      c := Ast.Child(t, n, 0);
      if (c # Ast.NoNode) & (Ast.Kind(t, c) = Ast.NIdent) & NameIs(t, c, "halt") then
        Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n), "L-11: halt outside a main module")
      end
    end;
    inc(n)
  end
end CheckNodes;

(*@ purpose: Проверить правила уровня модуля с корнем root: M-1, M-3, M-6, M-7, L-9, L-10, L-11,
      K-16, K-17, V-2, V-3, V-10.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: модуль без заголовка даёт ошибку M-1
*)
procedure Check*(t: Ast.Tree; root: integer; d: Diag.List);
  var kind: array 16 of char;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  CheckHeader(t, root, d, kind);
  CheckVars(t, root, kind, d);
  CheckImports(t, root, kind, d);
  CheckNodes(t, kind, d);
  LintTask.Check(t, root, kind, d);
  LintService.Check(t, root, kind, d)
end Check;

end LintModule.
