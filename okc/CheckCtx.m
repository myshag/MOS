(*@ module: CheckCtx
    kind: lib
    purpose: Общий контекст семантического анализа одного модуля: таблицы, область, диагностики.
    note: Открытая структура данных без инварианта (M-5): поля читают и меняют проверяющие
      модули. Tree -- проверяемое дерево, Diag -- список диагностик, Names, Types, Syms --
      общие таблицы, Sem -- результаты по узлам, Scope -- текущая область видимости, Proc --
      объект проверяемой процедуры (0 вне процедуры). Выражение с типом 0 считается ошибочным:
      о нём уже сообщено, повторные сообщения подавляются.
*)
module CheckCtx;

import Ast, Diag, Names, Predef, Sem, Symbols, Types;

const
  NameBuf = 256;     (* размер буфера имени *)
  MaxStrLen* = 511;  (* наибольшая длина строкового литерала *)

type
  Ctx* = pointer to CtxDesc;
  CtxDesc* = record
    tree*: Ast.Tree;
    diag*: Diag.List;
    names*: Names.Table;
    types*: Types.Table;
    syms*: Symbols.Table;
    sem*: Sem.Info;
    scope*: integer;
    modScope*: integer;
    proc*: integer;
    firstType*: integer;   (* типы с номерами от firstType созданы при проверке этого модуля *)
    strTypes*: array MaxStrLen + 1 of integer   (* типы строк по длине; 0 -- ещё не создан *)
  end;

(*@ purpose: Контекст для дерева t с диагностиками d и общими таблицами; Sem создаётся по числу
      узлов дерева, область -- пустая дочерняя к Universe.
    pre 20: (t # nil) & (d # nil) & (n # nil) & (ty # nil) & (s # nil)
    pre 21: Symbols.ScopeCount(s) < Symbols.MaxScopes
    post 60: result # nil
    post 61: (result.scope = result.modScope) & (result.proc = Symbols.NoObj)
    modifies: s^
    example: New(t, d, n, ty, s) готов к проверке модуля
*)
procedure New*(t: Ast.Tree; d: Diag.List; n: Names.Table; ty: Types.Table;
    s: Symbols.Table): Ctx;
  var result: Ctx; k: integer;
begin
  assert((t # nil) & (d # nil) & (n # nil) & (ty # nil) & (s # nil), 20);
  assert(Symbols.ScopeCount(s) < Symbols.MaxScopes, 21);
  new(result);
  result.tree := t; result.diag := d; result.names := n; result.types := ty; result.syms := s;
  result.sem := Sem.New(Ast.Count(t));
  result.modScope := Symbols.NewScope(s, Symbols.Universe);
  result.scope := result.modScope;
  result.proc := Symbols.NoObj;
  result.firstType := Types.Count(ty);
  for k := 0 to MaxStrLen do result.strTypes[k] := Types.NoType end;
  assert(result # nil, 60);
  assert((result.scope = result.modScope) & (result.proc = Symbols.NoObj), 61);
  return result
end New;

(*@ purpose: Контекст с новыми общими таблицами (Universe заполнена Predef) и пустым деревом --
      образец для Share при проверке нескольких модулей в общих таблицах.
    post 60: (result # nil) & (result.scope = result.modScope)
    modifies: -
    example: proto := Fresh(); затем Share(proto, t, d) для каждого модуля
*)
procedure Fresh*(): Ctx;
  var result: Ctx; n: Names.Table; s: Symbols.Table;
begin
  n := Names.New(); s := Symbols.New();
  Predef.Install(n, s);
  result := New(Ast.New(), Diag.New(), n, Types.New(), s);
  assert((result # nil) & (result.scope = result.modScope), 60);
  return result
end Fresh;

(*@ purpose: Контекст для дерева t с диагностиками d в общих таблицах образца proto.
    pre 20: (proto # nil) & (t # nil) & (d # nil)
    pre 21: Symbols.ScopeCount(proto.syms) < Symbols.MaxScopes
    post 60: (result # nil) & (result.syms = proto.syms) & (result.types = proto.types)
    modifies: proto.syms^
    example: Share(proto, t, d) -- контекст модуля, видящий реестр модулей из proto
*)
procedure Share*(proto: Ctx; t: Ast.Tree; d: Diag.List): Ctx;
  var result: Ctx;
begin
  assert((proto # nil) & (t # nil) & (d # nil), 20);
  assert(Symbols.ScopeCount(proto.syms) < Symbols.MaxScopes, 21);
  result := New(t, d, proto.names, proto.types, proto.syms);
  assert((result # nil) & (result.syms = proto.syms) & (result.types = proto.types), 60);
  return result
end Share;

(*@ purpose: Сообщить об ошибке с текстом text на позиции узла n.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    modifies: c.diag^
    example: Fail(c, n, "undeclared identifier")
*)
procedure Fail*(c: Ctx; n: integer; text: array of char);
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  Diag.Add(c.diag, Diag.Error, Ast.Line(c.tree, n), Ast.Col(c.tree, n), text)
end Fail;

(*@ purpose: Число ошибок в диагностиках контекста (чтобы не сообщать следствие уже найденной).
    pre 20: c # nil
    post 60: result >= 0
    modifies: -
    example: Errors(c) = 0 для нового контекста с пустым списком диагностик
*)
procedure Errors*(c: Ctx): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  result := Diag.Errors(c.diag);
  assert(result >= 0, 60);
  return result
end Errors;

(*@ purpose: Тип строкового литерала длины length (создаётся при первом обращении).
    pre 20: c # nil
    pre 21: (length >= 0) & (length <= MaxStrLen)
    pre 22: Types.CanMake(c.types, 0)
    post 60: (result >= 1) & (result < Types.Count(c.types))
    modifies: c.types^
    example: StrType(c, 3) -- тип TString длины 3, повторный вызов даёт тот же номер
*)
procedure StrType*(c: Ctx; length: integer): integer;
  var result: integer;
begin
  assert(c # nil, 20);
  assert((length >= 0) & (length <= MaxStrLen), 21);
  assert(Types.CanMake(c.types, 0), 22);
  if c.strTypes[length] = Types.NoType then
    c.strTypes[length] := Types.Make(c.types, Types.TString, Types.NoType, length)
  end;
  result := c.strTypes[length];
  assert((result >= 1) & (result < Types.Count(c.types)), 60);
  return result
end StrType;

(*@ purpose: Номер в таблице имён для имени узла n (создаётся при необходимости); -1, если у
      узла нет имени, оно слишком длинное или таблица имён заполнена.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    post 60: result >= -1
    modifies: c.names^
    example: для узла ident abc номер имени abc
*)
procedure NameId*(c: Ctx; n: integer): integer;
  var result, k: integer; buf: array NameBuf of char;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  result := -1;
  k := Ast.Str(c.tree, n);
  if (k >= 0) & (Ast.StringLength(c.tree, k) < len(buf)) & (Ast.StringLength(c.tree, k) > 0) then
    Ast.GetString(c.tree, k, buf);
    if (Names.Find(c.names, buf) >= 0) or Names.CanIntern(c.names, buf) then
      result := Names.Intern(c.names, buf)
    end
  end;
  assert(result >= -1, 60);
  return result
end NameId;

(*@ purpose: Объявить в текущей области c.scope объект вида kind с именем узла n и типом ty;
      отметить экспорт (exported) и записать объект и тип в Sem узла n. NoObj с сообщением об
      ошибке, если имя неверно, уже объявлено в этой области или таблица заполнена.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n)
    pre 22: (kind >= Symbols.OConst) & (kind <= Symbols.MaxKind) & (ty >= 0)
    post 60: (result = Symbols.NoObj) or (result < Symbols.ObjCount(c.syms))
    modifies: c.diag^, c.names^, c.syms^, c.sem^
    example: Declare(c, n, Symbols.OVar, Types.TInt, false) для описания var x: integer
*)
procedure Declare*(c: Ctx; n, kind, ty: integer; exported: boolean): integer;
  var result, id: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n), 21);
  assert((kind >= Symbols.OConst) & (kind <= Symbols.MaxKind) & (ty >= 0), 22);
  result := Symbols.NoObj;
  id := NameId(c, n);
  if id < 0 then Fail(c, n, "invalid name")
  elsif Symbols.Find(c.syms, c.scope, id) # Symbols.NoObj then Fail(c, n, "duplicate declaration")
  elsif Symbols.ObjCount(c.syms) >= Symbols.MaxObjects then Fail(c, n, "too many declarations")
  else
    result := Symbols.Add(c.syms, c.scope, kind, id, ty);
    if exported then Symbols.Set(c.syms, result, Symbols.FFlags, Symbols.Exported) end;
    Sem.Set(c.sem, n, ty, result)
  end;
  assert((result = Symbols.NoObj) or (result < Symbols.ObjCount(c.syms)), 60);
  return result
end Declare;

end CheckCtx.
