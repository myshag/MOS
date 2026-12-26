(*@ module: LintSize
    kind: lib
    purpose: Проверка ограничений размера по дереву модуля: S-1 (число экспортов) и S-2.
    note: S-1: не более 50 экспортированных процедур. S-2: процедура --
      не более 60 строк от procedure до end, не более 6 параметров, вложенность управляющих
      операторов не глубже 3; ветвь elsif вложенности не добавляет. Строки и длина строк
      проверяются по тексту в LintText. Каждое нарушение -- одна диагностика, текст начинается
      с номера правила.
*)
module LintSize;

import Ast, Diag;

const
  MaxExports = 50;
  MaxProcLines = 60;
  MaxParams = 6;
  MaxDepth = 3;

(*@ purpose: Добавить ошибку с текстом text на позицию узла n.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, n)
    modifies: d^
    example: Fail(t, n, d, "S-2: more than 6 parameters") добавляет ошибку на позицию n
*)
procedure Fail(t: Ast.Tree; n: integer; d: Diag.List; text: array of char);
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, n), 21);
  Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n), text)
end Fail;

(*@ purpose: Проверить, что узел вида kind -- управляющий оператор (if, case, while, repeat, for).
    modifies: -
    example: IsControl(Ast.NWhile) -- true, IsControl(Ast.NAssign) -- false
*)
procedure IsControl(kind: integer): boolean;
begin
  return (kind = Ast.NIf) or (kind = Ast.NCase) or (kind = Ast.NWhile) or (kind = Ast.NRepeat)
    or (kind = Ast.NFor)
end IsControl;

(*@ purpose: Поправка глубины для дочернего списка слота slot узла n вида k: -1 для ветви elsif
      (вложенный NIf с val 1 в слоте 2 оператора if; else с if внутри не считается), иначе 0.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    post 60: (result = 0) or (result = -1)
    modifies: -
    example: для if с elsif и слота 2 результат -1
*)
procedure Adjust(t: Ast.Tree; n, k, slot: integer): integer;
  var result, c: integer;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  result := 0;
  if (k = Ast.NIf) & (slot = 2) then
    c := Ast.Child(t, n, 2);
    if (c # Ast.NoNode) & (Ast.Kind(t, c) = Ast.NIf) & (Ast.Val(t, c) = 1) then result := -1 end
  end;
  assert((result = 0) or (result = -1), 60);
  return result
end Adjust;

(*@ purpose: Проверить вложенность списка операторов first: ошибка S-2 на операторе, глубина
      которого больше MaxDepth; level -- глубина объемлющего оператора. Спуск в дочерние
      списки узлов с номерами меньше bound.
    pre 20: (t # nil) & (d # nil)
    pre 21: (first = Ast.NoNode) or Ast.IsNode(t, first)
    pre 22: (level >= 0) & (level <= MaxDepth)
    variant: bound
    modifies: d^
    example: четыре вложенных if дают ошибку на самом внутреннем
*)
procedure Depth(t: Ast.Tree; first, bound, level: integer; d: Diag.List);
  var n, k, slot, lvl: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert((first = Ast.NoNode) or Ast.IsNode(t, first), 21);
  assert((level >= 0) & (level <= MaxDepth), 22);
  n := first;
  (*@ invariant -: проверены узлы списка до n и их потомки
      variant: Ast.Count(t) - n
  *)
  while (n # Ast.NoNode) & (n < bound) do
    k := Ast.Kind(t, n);
    lvl := level;
    if IsControl(k) then inc(lvl) end;
    if lvl > MaxDepth then
      Fail(t, n, d, "S-2: statements are nested deeper than 3")
    else
      for slot := 0 to Ast.Children - 1 do
        Depth(t, Ast.Child(t, n, slot), n, lvl + Adjust(t, n, k, slot), d)
      end
    end;
    n := Ast.Next(t, n)
  end
end Depth;

(*@ purpose: Проверить число параметров, длину и вложенность процедуры proc (S-2).
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    modifies: d^
    example: процедура из 61 строки даёт ошибку S-2
*)
procedure CheckProc(t: Ast.Tree; proc: integer; d: Diag.List);
  var n, count: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  if Ast.EndLine(t, proc) - Ast.Line(t, proc) + 1 > MaxProcLines then
    Fail(t, proc, d, "S-2: procedure is longer than 60 lines")
  end;
  count := 0;
  n := Ast.Child(t, proc, 0);
  (*@ invariant -: count -- число параметров до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    inc(count);
    n := Ast.Next(t, n)
  end;
  if count > MaxParams then
    Fail(t, proc, d, "S-2: more than 6 parameters")
  end;
  Depth(t, Ast.Child(t, proc, 3), proc, 0, d)
end CheckProc;

(*@ purpose: Учесть процедуру proc в числе экспортов; при превышении предела -- предупреждение S-1.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    modifies: exports, d^
    example: тринадцатая экспортированная процедура даёт предупреждение S-1
*)
procedure CountExport(t: Ast.Tree; proc: integer; d: Diag.List; var exports: integer);
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  if Ast.Val(t, proc) = 1 then
    inc(exports);
    if exports = MaxExports + 1 then
      Diag.Add(d, Diag.Error, Ast.Line(t, proc), Ast.Col(t, proc),
        "S-1: more than 50 exported procedures")
    end
  end
end CountExport;

(*@ purpose: Проверить S-1 (число экспортов) и S-2 для каждой процедуры модуля с корнем root.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: тринадцать экспортированных процедур дают предупреждение S-1
*)
procedure Check*(t: Ast.Tree; root: integer; d: Diag.List);
  var n, exports: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  exports := 0;
  n := Ast.Child(t, root, 1);
  (*@ invariant -: exports -- число экспортированных процедур среди описаний до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    if Ast.Kind(t, n) = Ast.NProcDecl then
      CountExport(t, n, d, exports);
      CheckProc(t, n, d)
    end;
    n := Ast.Next(t, n)
  end
end Check;

end LintSize.
