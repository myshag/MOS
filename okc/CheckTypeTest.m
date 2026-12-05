(*@ module: CheckTypeTest
    kind: test
    purpose: Тесты контракта CheckType.
*)
module CheckTypeTest;

import Ast, CheckCtx, CheckType, Diag, Names, Out, ParseType, Predef, PState, Strings, Symbols,
  Types;

var
  n: Names.Table;
  ty: Types.Table;
  sy: Symbols.Table;
  d: Diag.List;
  t: Ast.Tree;
  c: CheckCtx.Ctx;
  p: PState.Parser;
  root, rec, modScope, a, b, r, bad, i: integer;
  buf: array 1024 of char;

(*@ purpose: Объявить в области c.scope объект name вида kind с типом typ.
    modifies: state
*)
procedure Declare(name: array of char; kind, typ: integer);
  var o: integer;
begin
  o := Symbols.Add(sy, c.scope, kind, Names.Intern(n, name), typ)
end Declare;

(*@ purpose: Подготовить контекст и разобрать text как тип в root.
    modifies: state
*)
procedure Prepare(text: array of char);
  var o: integer;
begin
  d := Diag.New();
  t := Ast.New();
  p := PState.New(text, t, d);
  root := ParseType.Type(p);
  assert(~PState.Failed(p));
  c := CheckCtx.New(t, d, n, ty, sy);
  c.firstType := 1;   (* записи окружения теста -- свои: их поля доступны *)
  Declare("R", Symbols.OType, rec);
  Declare("K", Symbols.OConst, Types.TInt);
  Symbols.Set(sy, Symbols.Find(sy, c.scope, Names.Intern(n, "K")), Symbols.FValue, 4);
  Symbols.Set(sy, Symbols.Find(sy, c.scope, Names.Intern(n, "K")), Symbols.FAux, 1);
  Declare("v", Symbols.OVar, Types.TInt);
  Declare("M", Symbols.OModule, Types.NoType);
  o := Symbols.Find(sy, c.scope, Names.Intern(n, "M"));
  Symbols.Set(sy, o, Symbols.FAux, modScope)
end Prepare;

(*@ purpose: Разрешить text (direct) и проверить отсутствие ошибок; вернуть тип.
    modifies: state
*)
procedure Ok(text: array of char; direct: boolean): integer;
  var result: integer;
begin
  Prepare(text);
  result := CheckType.Resolve(c, root, direct);
  assert(Diag.Errors(d) = 0);
  assert(result # Types.NoType);
  return result
end Ok;

(*@ purpose: Сверить диагностики: одна ошибка с текстом msg; иначе печать и bad + 1.
    modifies: state
*)
procedure Report(text, msg: array of char);
  var m: array Diag.MaxText of char;
begin
  m[0] := 0X;
  if Diag.Total(d) >= 1 then Diag.GetText(d, 0, m) end;
  if (Diag.Errors(d) # 1) or (m # msg) then
    Out.String(text); Out.String(" -> "); Out.Int(Diag.Errors(d), 0); Out.String(" ");
    Out.String(m); Out.Ln; inc(bad)
  end
end Report;

(*@ purpose: Проверить, что text даёт ровно одну ошибку с текстом msg и тип 0.
    modifies: state
*)
procedure Bad(text: array of char; direct: boolean; msg: array of char);
begin
  Prepare(text);
  assert(CheckType.Resolve(c, root, direct) = Types.NoType);
  Report(text, msg)
end Bad;

(*@ purpose: Проверить, что text даёт ровно одну ошибку с текстом msg (тип всё равно строится).
    modifies: state
*)
procedure Once(text: array of char; direct: boolean; msg: array of char);
begin
  Prepare(text);
  assert(CheckType.Resolve(c, root, direct) # Types.NoType);
  Report(text, msg)
end Once;

begin
  bad := 0;
  n := Names.New(); ty := Types.New(); sy := Symbols.New();
  Predef.Install(n, sy);
  rec := Types.Make(ty, Types.KRecord, Types.NoType, 0);
  modScope := Symbols.NewScope(sy, Symbols.Universe);
  a := Symbols.Add(sy, modScope, Symbols.OType, Names.Intern(n, "T"), Types.TLong);
  Symbols.Set(sy, a, Symbols.FFlags, Symbols.Exported);

  assert(Ok("integer", false) = Types.TInt);
  assert(Ok("M.T", false) = Types.TLong);
  a := Ok("array 10 of integer", false);
  assert((Types.Kind(ty, a) = Types.KArray) & (Types.Len(ty, a) = 10));
  assert(Types.Base(ty, a) = Types.TInt);
  a := Ok("array 2, 3 of char", false);
  assert((Types.Len(ty, a) = 2) & (Types.Len(ty, Types.Base(ty, a)) = 3));
  assert(Types.Base(ty, Types.Base(ty, a)) = Types.TChar);
  a := Ok("array K of integer", false);
  assert(Types.Len(ty, a) = 4);
  a := Ok("array of integer", false);
  assert(Types.Len(ty, a) = Types.Open);
  assert(Ok("R", false) = rec);
  a := Ok("record x, y: integer; z*: char end", true);
  assert((Types.Kind(ty, a) = Types.KRecord) & (Types.MemberCount(ty, a) = 3));
  assert((Types.MemberType(ty, a, 1) = Types.TInt) & (Types.MemberType(ty, a, 2) = Types.TChar));
  assert((Types.MemberFlag(ty, a, 0) = 0) & (Types.MemberFlag(ty, a, 2) = 1));
  b := Ok("pointer to R", true);
  assert((Types.Kind(ty, b) = Types.KPointer) & (Types.Base(ty, b) = rec));
  r := Ok("procedure (a: integer; var b: char): boolean", false);
  assert((Types.Kind(ty, r) = Types.KProc) & (Types.Base(ty, r) = Types.TBool));
  assert((Types.MemberCount(ty, r) = 2) & (Types.MemberFlag(ty, r, 0) = 0));
  assert((Types.MemberFlag(ty, r, 1) = 1) & (Types.MemberType(ty, r, 1) = Types.TChar));
  r := Ok("procedure", false);
  assert((Types.Kind(ty, r) = Types.KProc) & (Types.Base(ty, r) = Types.NoType));
  a := Ok("procedure (s: array of char)", false);
  assert(Types.Len(ty, Types.MemberType(ty, a, 0)) = Types.Open);

  Bad("Undeclared", false, "undeclared identifier");
  Bad("K", false, "type name expected");
  Bad("v", false, "type name expected");
  Bad("M", false, "type name expected");
  Bad("M.U", false, "name is not exported by the module");
  Bad("array 0 of integer", false, "invalid array length");
  Bad("array v of integer", false, "constant integer expected");
  Bad("array 3 of array of integer", false, "open array as an element");
  Bad("record x: integer end", false, "record and pointer types must be named");
  Bad("pointer to R", false, "record and pointer types must be named");
  Bad("pointer to integer", true, "pointer base must be a record or an array");
  Once("record x: integer; x: char end", true, "duplicate field");
  Once("record a: array of char end", true, "open array as a field");
  Once("procedure (a: integer): R", false, "result must be a basic or pointer type");
  Bad("v.T", false, "module name expected");
  Bad("abs.T", false, "module name expected");
  Bad("R.x", false, "module name expected");
  Once("record a, b: K end", true, "type name expected");
  assert(Types.MemberCount(ty, CheckType.Resolve(c, root, true)) = 0);
  assert(Diag.Errors(d) = 1);
  Once("record a, b: Undeclared end", true, "undeclared identifier");
  Once("procedure (a: integer; a: char)", false, "duplicate parameter");
  Once("procedure (a, b: Undeclared)", false, "undeclared identifier");

  Bad("array 1, 2, 3, 4, 5, 6, 7, 8, 9 of integer", false, "too many array dimensions");
  buf := "record ";
  for i := 1 to 300 do Strings.Append("x", buf) end;
  Strings.Append(": integer end", buf);
  Once(buf, true, "invalid field name");
  buf := "procedure (";
  for i := 1 to 300 do Strings.Append("x", buf) end;
  Strings.Append(": integer)", buf);
  Once(buf, false, "invalid parameter name");

  (* пулы заполнены *)
  r := Types.Make(ty, Types.KProc, Types.NoType, 0); i := 0;
  (*@ invariant -: добавлено i параметров, не больше 100 в одном типе
      variant: Types.MaxMembers - i
  *)
  while Types.CanMake(ty, 1) do
    if Types.MemberCount(ty, r) = 100 then r := Types.Make(ty, Types.KProc, Types.NoType, 0) end;
    Types.AddMember(ty, r, 0, Types.TInt, 0); inc(i)
  end;
  Once("record x: integer end", true, "too many members");
  Once("procedure (a: integer)", false, "too many members");
  (*@ invariant -: создаются типы, пока есть место
      variant: Types.MaxTypes - Types.Count(ty)
  *)
  while Types.CanMake(ty, 0) do a := Types.Make(ty, Types.KPointer, rec, 0) end;
  Bad("array 3 of integer", false, "too many types");
  Bad("array of integer", false, "too many types");
  Bad("record x: integer end", true, "too many types");
  Prepare("pointer to R");
  assert(CheckType.Resolve(c, root, true) = Types.NoType);
  Report("pointer to R", "too many types");
  assert(bad = 0);

  Out.String("CheckTypeTest: OK"); Out.Ln
end CheckTypeTest.
