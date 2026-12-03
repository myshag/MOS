(*@ module: Unit
    kind: adt
    purpose: Разобранный модуль программы: дерево, имя, список импорта и его семантическая
      проверка в общих таблицах.
    invariant 100: Valid
    note: Ошибки разбора уходят в собственный список диагностик единицы и наружу не выдаются
      (их сообщает линтер); модуль с ошибкой разбора не проверяется. Ошибки проверки пишутся в
      список, переданный в Check.
*)
module Unit;

import Ast, CheckCtx, CheckDecl, Diag, ParseDecl, PState, Scan;

const
  NameLen = 64;   (* наибольшая длина имени модуля с завершающим 0X *)

type
  Unit* = pointer to UnitDesc;
  UnitDesc = record
    tree: Ast.Tree;
    root: integer;       (* узел NModule; NoNode при ошибке разбора *)
    name: array NameLen of char;
    ctx: CheckCtx.Ctx;   (* контекст проверки; nil до Check *)
    failed: boolean
  end;

(*@ purpose: Инвариант типа: дерево есть; без ошибки разбора корень -- узел NModule.
    modifies: -
*)
procedure Valid(u: Unit): boolean;
begin
  return (u # nil) & (u.tree # nil)
    & (u.failed or Ast.IsNode(u.tree, u.root) & (Ast.Kind(u.tree, u.root) = Ast.NModule))
end Valid;

(*@ purpose: Имя модуля из заголовка текста text (после аннотаций) в name; "" -- если
      заголовка нет или имя слишком длинное.
    modifies: name
    example: для текста с аннотацией модуля и заголовком module M; name = "M"
*)
procedure HeadName(text: array of char; var name: array of char);
  var sc: Scan.Scanner; d: Diag.List;
begin
  d := Diag.New();
  sc := Scan.New(text, d);
  name[0] := 0X;
  (*@ invariant -: пропущенные лексемы -- аннотации
      variant: Scan.Size(sc) - Scan.Offset(sc)
  *)
  while (Scan.Kind(sc) = Scan.Annotation) & (Diag.Errors(d) = 0) do Scan.Next(sc, d) end;
  if Scan.Kind(sc) = Scan.KwModule then
    Scan.Next(sc, d);
    if (Scan.Kind(sc) = Scan.Ident) & (Scan.LexemeLength(sc) < len(name)) then
      Scan.GetLexeme(sc, name)
    end
  end
end HeadName;

(*@ purpose: Разобрать текст модуля text.
    post 60: result # nil
    modifies: -
    example: Parse("module M; end M.") -- единица без ошибки с именем M
*)
procedure Parse*(text: array of char): Unit;
  var result: Unit; p: PState.Parser; d: Diag.List;
begin
  new(result);
  result.tree := Ast.New();
  d := Diag.New();
  p := PState.New(text, result.tree, d);
  result.root := ParseDecl.Module(p);
  result.ctx := nil;
  result.failed := PState.Failed(p) or (Diag.Errors(d) > 0)
    or ~Ast.IsNode(result.tree, result.root);
  if result.failed then result.root := Ast.NoNode end;
  HeadName(text, result.name);
  assert(result # nil, 60);
  assert(Valid(result), 100);
  return result
end Parse;

(*@ purpose: Разбор закончился ошибкой.
    pre 20: Valid(u)
    modifies: -
    example: Failed(Parse("module")) = true
*)
procedure Failed*(u: Unit): boolean;
  var result: boolean;
begin
  assert(Valid(u), 20);
  result := u.failed;
  return result
end Failed;

(*@ purpose: Имя строки str дерева единицы в s ("" при слишком длинном имени).
    pre 20: Valid(u)
    pre 21: (str >= 0) & (str < Ast.StringCount(u.tree))
    modifies: s
    example: для строки "Out" s = "Out"
*)
procedure GetStr(u: Unit; str: integer; var s: array of char);
begin
  assert(Valid(u), 20);
  assert((str >= 0) & (str < Ast.StringCount(u.tree)), 21);
  s[0] := 0X;
  if Ast.StringLength(u.tree, str) < len(s) then Ast.GetString(u.tree, str, s) end
end GetStr;

(*@ purpose: Имя модуля из заголовка в s (известно и при ошибке разбора дальше заголовка; "" --
      если заголовка нет; длинное имя усекается до размера s).
    pre 20: Valid(u)
    pre 21: len(s) >= 1
    modifies: s
    example: для module M; end M. s = "M"
*)
procedure GetName*(u: Unit; var s: array of char);
begin
  assert(Valid(u), 20);
  assert(len(s) >= 1, 21);
  copy(u.name, s)
end GetName;

(*@ purpose: Число импортируемых модулей (0 при ошибке разбора).
    pre 20: Valid(u)
    post 60: result >= 0
    modifies: -
    example: для import Out, Strings результат 2
*)
procedure ImportCount*(u: Unit): integer;
  var result, n: integer;
begin
  assert(Valid(u), 20);
  result := 0;
  if ~u.failed then
    n := Ast.Child(u.tree, u.root, 0);
    (*@ invariant -: result -- число узлов импорта до n
        variant: Ast.Count(u.tree) - n
    *)
    while n # Ast.NoNode do
      if Ast.Kind(u.tree, n) = Ast.NImport then inc(result) end;
      n := Ast.Next(u.tree, n)
    end
  end;
  assert(result >= 0, 60);
  return result
end ImportCount;

(*@ purpose: Имя k-го импортируемого модуля в s.
    pre 20: Valid(u)
    pre 21: (k >= 0) & (k < ImportCount(u))
    pre 22: len(s) >= 1
    modifies: s
    example: для import Out, Strings и k = 1 s = "Strings"
*)
procedure GetImport*(u: Unit; k: integer; var s: array of char);
  var n, i: integer;
begin
  assert(Valid(u), 20);
  assert((k >= 0) & (k < ImportCount(u)), 21);
  assert(len(s) >= 1, 22);
  n := Ast.Child(u.tree, u.root, 0); i := -1; s[0] := 0X;
  (*@ invariant -: i -- номер последнего узла импорта до n
      variant: Ast.Count(u.tree) - n
  *)
  while (n # Ast.NoNode) & (i < k) do
    if Ast.Kind(u.tree, n) = Ast.NImport then inc(i) end;
    if i = k then GetStr(u, Ast.Str(u.tree, n), s) end;
    n := Ast.Next(u.tree, n)
  end
end GetImport;

(*@ purpose: Проверить модуль в общих таблицах образца proto с реестром registry; ошибки --
      в d; модуль добавляется в реестр.
    pre 20: Valid(u) & ~Failed(u)
    pre 21: (proto # nil) & (d # nil) & (registry >= 1)
    modifies: proto.syms^, proto.types^, proto.names^, d^
    example: после Check модуля M его можно импортировать
*)
procedure Check*(u: Unit; proto: CheckCtx.Ctx; registry: integer; d: Diag.List);
  var c: CheckCtx.Ctx;
begin
  assert(Valid(u) & ~Failed(u), 20);
  assert((proto # nil) & (d # nil) & (registry >= 1), 21);
  c := CheckCtx.Share(proto, u.tree, d);
  CheckDecl.Module(c, u.root, registry);
  u.ctx := c
end Check;

(*@ purpose: Единица проверена (вызван Check).
    pre 20: Valid(u)
    modifies: -
    example: Checked(Parse("module M; end M.")) = false
*)
procedure Checked*(u: Unit): boolean;
  var result: boolean;
begin
  assert(Valid(u), 20);
  result := u.ctx # nil;
  return result
end Checked;

(*@ purpose: Контекст проверки единицы (дерево, семантика, таблицы) для генерации кода.
    pre 20: Valid(u) & Checked(u)
    post 60: result # nil
    modifies: -
    example: Ctx(u).tree -- дерево модуля
*)
procedure Ctx*(u: Unit): CheckCtx.Ctx;
  var result: CheckCtx.Ctx;
begin
  assert(Valid(u) & Checked(u), 20);
  result := u.ctx;
  assert(result # nil, 60);
  return result
end Ctx;

(*@ purpose: Корневой узел NModule единицы.
    pre 20: Valid(u) & ~Failed(u)
    modifies: -
    example: Ast.Kind(Ctx(u).tree, Root(u)) = Ast.NModule
*)
procedure Root*(u: Unit): integer;
  var result: integer;
begin
  assert(Valid(u) & ~Failed(u), 20);
  result := u.root;
  return result
end Root;

(*@ purpose: Сообщить об ошибке msg модуля в d (на позиции имени модуля).
    pre 20: Valid(u) & ~Failed(u)
    pre 21: d # nil
    modifies: d^
    example: Fail(u, d, "cyclic import")
*)
procedure Fail*(u: Unit; d: Diag.List; msg: array of char);
begin
  assert(Valid(u) & ~Failed(u), 20);
  assert(d # nil, 21);
  Diag.Add(d, Diag.Error, Ast.Line(u.tree, u.root), Ast.Col(u.tree, u.root), msg)
end Fail;

end Unit.
