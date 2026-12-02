(*@ module: CheckCase
    kind: lib
    purpose: Проверка заголовка оператора case: выражение выбора и метки вариантов.
    note: Операторы вариантов проверяет CheckStmt. Метки -- константы того же вида, что и
      выражение (целые или знаки); диапазоны непусты и не пересекаются.
*)
module CheckCase;

import Ast, CheckArg, CheckCtx, CheckExpr, TypeRel, Types;

const
  MaxLabels* = 1024;   (* наибольшее число меток (диапазонов) в одном case *)

type
  Bounds = array MaxLabels of longint;

(*@ purpose: Тип t подходит для выбора: целое или знак (строка из одного знака -- знак).
    pre 20: c # nil
    pre 21: (t >= 1) & (t < Types.Count(c.types))
    modifies: -
    example: IsChar(c, тип строки "a") -- истина
*)
procedure IsChar(c: CheckCtx.Ctx; t: integer): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  assert((t >= 1) & (t < Types.Count(c.types)), 21);
  result := (Types.Kind(c.types, t) = Types.TChar)
    or (Types.Kind(c.types, t) = Types.TString) & (Types.Len(c.types, t) = 1);
  return result
end IsChar;

(*@ purpose: Проверить одну границу метки e при выражении выбора знакового (isChar) или целого
      вида; значение границы -- в v. Ложь при ошибке (о ней сообщено).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, e)
    modifies: c.diag^, c.names^, c.types^, c.sem^, v
    example: метка "a" при выборе по знаку даёт v = 97
*)
procedure Bound(c: CheckCtx.Ctx; e: integer; isChar: boolean; var v: longint): boolean;
  var result: boolean; t: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, e), 21);
  v := 0;
  t := CheckExpr.Expr(c, e);
  result := t # Types.NoType;
  if ~result then (* ошибка уже сообщена *)
  elsif ~CheckArg.IsConst(c, e) then
    CheckCtx.Fail(c, e, "constant expected"); result := false
  elsif (isChar # IsChar(c, t)) or ~isChar & ~TypeRel.IsInteger(c.types, t) then
    CheckCtx.Fail(c, e, "case label of wrong type"); result := false
  else v := CheckArg.Value(c, e)
  end;
  return result
end Bound;

(*@ purpose: Диапазон [lo, hi] пересекается с одним из диапазонов [los[i], his[i]], i < count.
    pre 20: (count >= 0) & (count <= MaxLabels)
    modifies: -
    example: [3, 5] пересекается с [5, 9]
*)
procedure Overlaps(var los, his: Bounds; count: integer; lo, hi: longint): boolean;
  var result: boolean; i: integer;
begin
  assert((count >= 0) & (count <= MaxLabels), 20);
  result := false; i := 0;
  (*@ invariant -: result -- пересечение с одним из диапазонов 0..i-1
      variant: count - i
  *)
  while ~result & (i < count) do
    result := (lo <= his[i]) & (los[i] <= hi);
    inc(i)
  end;
  return result
end Overlaps;

(*@ purpose: Проверить метку r (NRange) и записать её диапазон в los, his под номером count
      (count увеличивается при успехе).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, r) & (Ast.Kind(c.tree, r) = Ast.NRange)
    pre 22: (count >= 0) & (count <= MaxLabels)
    post 60: (count >= 0) & (count <= MaxLabels)
    modifies: c.diag^, c.names^, c.types^, c.sem^, los, his, count
    example: метки 1, 3..5 записываются как [1, 1] и [3, 5]
*)
procedure Label(c: CheckCtx.Ctx; r: integer; isChar: boolean; var los, his: Bounds;
    var count: integer);
  var lo, hi: longint; ok: boolean;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, r) & (Ast.Kind(c.tree, r) = Ast.NRange), 21);
  assert((count >= 0) & (count <= MaxLabels), 22);
  ok := Bound(c, Ast.Child(c.tree, r, 0), isChar, lo);
  hi := lo;
  if Ast.Child(c.tree, r, 1) # Ast.NoNode then
    ok := Bound(c, Ast.Child(c.tree, r, 1), isChar, hi) & ok
  end;
  if ~ok then (* ошибка уже сообщена *)
  elsif lo > hi then CheckCtx.Fail(c, r, "empty case label range")
  elsif Overlaps(los, his, count, lo, hi) then CheckCtx.Fail(c, r, "duplicate case label")
  elsif count = MaxLabels then CheckCtx.Fail(c, r, "too many case labels")
  else los[count] := lo; his[count] := hi; inc(count)
  end;
  assert((count >= 0) & (count <= MaxLabels), 60)
end Label;

(*@ purpose: Проверить выражение выбора и метки всех вариантов оператора case n.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NCase)
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: case i of 1: ... | 1: ... else ... end -- ошибка повторной метки
*)
procedure Head*(c: CheckCtx.Ctx; n: integer);
  var t, arm, r, count: integer; isChar: boolean; los, his: Bounds;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NCase), 21);
  t := CheckExpr.Expr(c, Ast.Child(c.tree, n, 0));
  if (t # Types.NoType) & ~IsChar(c, t) & ~TypeRel.IsInteger(c.types, t) then
    CheckCtx.Fail(c, Ast.Child(c.tree, n, 0), "integer or character expected");
    t := Types.NoType
  end;
  arm := Ast.Child(c.tree, n, 1); count := 0;
  (*@ invariant -: метки вариантов до arm проверены (если тип выбора известен)
      variant: Ast.Count(c.tree) - arm
  *)
  while (t # Types.NoType) & (arm # Ast.NoNode) do
    if Ast.Kind(c.tree, arm) = Ast.NArm then
      isChar := IsChar(c, t); r := Ast.Child(c.tree, arm, 0);
      (*@ invariant -: метки до r проверены
          variant: Ast.Count(c.tree) - r
      *)
      while r # Ast.NoNode do Label(c, r, isChar, los, his, count); r := Ast.Next(c.tree, r) end
    end;
    arm := Ast.Next(c.tree, arm)
  end
end Head;

end CheckCase.
