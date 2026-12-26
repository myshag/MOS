(*@ module: IrShare
    kind: lib
    purpose: Когда параметр-значение -- открытый массив можно не копировать: процедура
      получает адрес фактического параметра, и это ненаблюдаемо.
    note: Копия нужна, только если массив изменяется во время вызова: самой процедурой
      (присваивание, передача как var, inc и т. п.) или кем-то ещё. Второго не бывает, если
      модуль процедуры вида lib или adt (по M-3 и M-6 ни у него, ни у всего, что он может
      вызвать, нет переменных уровня модуля), а у процедуры нет var-параметров и параметров,
      содержащих указатели или процедуры (иначе можно добраться до памяти вызывающего). Так
      Strings.Length получает строку без копии, как CONST-параметр obc.
*)
module IrShare;

import Annot, Ast, Diag, IrCtx, Predef, Symbols, Types;

const
  MaxDepth = 16;    (* глубина вложенности типов, дальше -- считается содержащим указатель *)
  KindLen = 8192;    (* наибольший текст заголовка модуля *)

(*@ purpose: Модуль текущего дерева g.c.tree -- вида lib или adt (по заголовку).
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для модуля Strings из std -- истина
*)
procedure PureModule(g: IrCtx.Gen): boolean;
  var result: boolean; root, h, i: integer; a: Annot.Annotation;
    text: array KindLen of char;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := false; root := Ast.Count(g.c.tree) - 1;
  (*@ invariant -: узлы после root -- не NModule
      variant: root
  *)
  while (root > 0) & (Ast.Kind(g.c.tree, root) # Ast.NModule) do dec(root) end;
  if Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule) then
    h := Ast.Child(g.c.tree, root, 3);
    if (h # Ast.NoNode) & (Ast.StringLength(g.c.tree, Ast.Str(g.c.tree, h)) < KindLen) then
      Ast.GetString(g.c.tree, Ast.Str(g.c.tree, h), text);
      a := Annot.Parse(text, 1, 1, Diag.New());
      i := Annot.Find(a, Annot.KKind, 0);
      if i >= 0 then
        Annot.GetText(a, i, text); result := (text = "lib") or (text = "adt")
      end
    end
  end;
  return result
end PureModule;

(*@ purpose: Тип t содержит указатель или процедуру (depth -- оставшаяся глубина).
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для array of char -- ложь; для record p: Ptr end -- истина
*)
procedure HasRef(g: IrCtx.Gen; t, depth: integer): boolean;
  var result: boolean; k, i: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  k := Types.Kind(g.c.types, t);
  if depth <= 0 then result := true
  elsif (k = Types.KPointer) or (k = Types.KProc) then result := true
  elsif k = Types.KArray then result := HasRef(g, Types.Base(g.c.types, t), depth - 1)
  elsif k = Types.KRecord then
    result := false;
    if Types.Base(g.c.types, t) # Types.NoType then
      result := HasRef(g, Types.Base(g.c.types, t), depth - 1)
    end;
    (*@ invariant -: поля 0 .. i - 1 учтены в result
        variant: Types.MemberCount(g.c.types, t) - i
    *)
    for i := 0 to Types.MemberCount(g.c.types, t) - 1 do
      result := result or HasRef(g, Types.MemberType(g.c.types, t, i), depth - 1)
    end
  else result := false
  end;
  return result
end HasRef;

(*@ purpose: У процедуры с сигнатурой sig нет var-параметров и параметров со ссылками.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (sig >= 1) & (Types.Kind(g.c.types, sig) = Types.KProc)
    modifies: -
    example: для procedure (s: array of char) -- истина
*)
procedure Closed(g: IrCtx.Gen; sig: integer): boolean;
  var result: boolean; k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((sig >= 1) & (Types.Kind(g.c.types, sig) = Types.KProc), 21);
  result := true;
  (*@ invariant -: параметры 0 .. k - 1 не var и без ссылок, если result
      variant: Types.MemberCount(g.c.types, sig) - k
  *)
  for k := 0 to Types.MemberCount(g.c.types, sig) - 1 do
    if (Types.MemberFlag(g.c.types, sig, k) = 1)
        or HasRef(g, Types.MemberType(g.c.types, sig, k), MaxDepth) then
      result := false
    end
  end;
  return result
end Closed;

(*@ purpose: Объект, которому принадлежит обозначение d (основа выбора поля, индекса,
      разыменования), или Symbols.NoObj.
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для s[i] -- объект s
*)
procedure Root(g: IrCtx.Gen; d: integer): integer;
  var result, k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := Symbols.NoObj;
  (*@ invariant -: d -- основа исходного обозначения
      variant: d
  *)
  while (result = Symbols.NoObj) & (d # Ast.NoNode) do
    k := Ast.Kind(g.c.tree, d);
    if (k = Ast.NIdent) or (k = Ast.NSelect) & (IrCtx.ObjOf(g, d) # Symbols.NoObj) then
      result := IrCtx.ObjOf(g, d); d := Ast.NoNode
    elsif (k = Ast.NSelect) or (k = Ast.NIndex) or (k = Ast.NDeref) then
      d := Ast.Child(g.c.tree, d, 0)
    else d := Ast.NoNode
    end
  end;
  return result
end Root;

(*@ purpose: Вызов c (NCall или NCallStmt) изменяет свой аргумент номер k.
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: inc(x) изменяет аргумент 0; Strings.Append(a, b) -- аргумент 1
*)
procedure Changes(g: IrCtx.Gen; c, k: integer): boolean;
  var result: boolean; f, o, b, sig: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  f := Ast.Child(g.c.tree, c, 0); o := IrCtx.ObjOf(g, f); sig := IrCtx.TypeOf(g, f);
  if (o # Symbols.NoObj) & (Symbols.Get(g.c.syms, o, Symbols.FKind) = Symbols.OBuiltin) then
    b := short(Symbols.Get(g.c.syms, o, Symbols.FAux));
    result := (b = Predef.BCopy) & (k = 1) or (k = 0) & ((b = Predef.BNew) or (b = Predef.BDispose)
      or (b = Predef.BInc) or (b = Predef.BDec) or (b = Predef.BIncl) or (b = Predef.BExcl))
  elsif (sig >= 1) & (Types.Kind(g.c.types, sig) = Types.KProc)
      & (k < Types.MemberCount(g.c.types, sig)) then
    result := Types.MemberFlag(g.c.types, sig, k) = 1
  else result := true
  end;
  return result
end Changes;

(*@ purpose: Узел n или его потомки (включая следующие в списке, если list) изменяют
      объект o.
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для s[0] := 0X и объекта s -- истина
*)
procedure Writes(g: IrCtx.Gen; n, o: integer; list: boolean): boolean;
  var result: boolean; k, a, i, slot: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := false;
  (*@ invariant -: узлы списка до n не изменяют o, если ~result
      variant: Ast.Count(g.c.tree) - n
  *)
  while ~result & (n # Ast.NoNode) do
    k := Ast.Kind(g.c.tree, n);
    if k = Ast.NAssign then result := Root(g, Ast.Child(g.c.tree, n, 0)) = o
    elsif (k = Ast.NCall) or (k = Ast.NCallStmt) then
      a := Ast.Child(g.c.tree, n, 1); i := 0;
      (*@ invariant -: аргументы 0 .. i - 1 не изменяются или result
          variant: Ast.Count(g.c.tree) - a
      *)
      while ~result & (a # Ast.NoNode) do
        result := (Root(g, a) = o) & Changes(g, n, i); a := Ast.Next(g.c.tree, a); inc(i)
      end
    end;
    (*@ invariant -: поддеревья 0 .. slot - 1 не изменяют o или result
        variant: 4 - slot
    *)
    for slot := 0 to 3 do
      if ~result then result := Writes(g, Ast.Child(g.c.tree, n, slot), o, true) end
    end;
    if list then n := Ast.Next(g.c.tree, n) else n := Ast.NoNode end
  end;
  return result
end Writes;

(*@ purpose: Параметр-значение o процедуры proc (открытый массив) можно передать без копии.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, proc) & (Ast.Kind(g.c.tree, proc) = Ast.NProcDecl)
    pre 22: o >= 1
    modifies: -
    example: Shared(g, procedure Length(s: array of char), объект s) = true в модуле lib
*)
procedure Shared*(g: IrCtx.Gen; proc, o: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, proc) & (Ast.Kind(g.c.tree, proc) = Ast.NProcDecl), 21);
  assert(o >= 1, 22);
  result := PureModule(g) & Closed(g, IrCtx.TypeOf(g, proc));
  if result then result := ~Writes(g, Ast.Child(g.c.tree, proc, 3), o, true) end;
  return result
end Shared;

end IrShare.
