(*@ module: CheckTypeTest
    kind: test
    purpose: Тесты контракта CheckType.
*)
module CheckTypeTest;

import Ast, CheckCtx, CheckType, Diag, Names, Out, ParseType, Predef, PState, Symbols, Types;

var
  n: Names.Table;
  ty: Types.Table;
  sy: Symbols.Table;
  d: Diag.List;
  t: Ast.Tree;
  c: CheckCtx.Ctx;
  p: PState.Parser;
  root, rec, modScope, a, b, r: integer;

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

(*@ purpose: Проверить, что text даёт ровно одну ошибку и тип 0.
    modifies: state
*)
procedure Bad(text: array of char; direct: boolean);
begin
  Prepare(text);
  assert(CheckType.Resolve(c, root, direct) = Types.NoType);
  assert(Diag.Errors(d) = 1)
end Bad;

(*@ purpose: Проверить, что запись text даёт ровно одну ошибку (тип всё равно строится).
    modifies: state
*)
procedure Once(text: array of char; direct: boolean);
begin
  Prepare(text);
  assert(CheckType.Resolve(c, root, direct) # Types.NoType);
  assert(Diag.Errors(d) = 1)
end Once;

begin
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

  Bad("Undeclared", false);
  Bad("K", false);
  Bad("v", false);
  Bad("M", false);
  Bad("M.U", false);
  Bad("array 0 of integer", false);
  Bad("array v of integer", false);
  Bad("array 3 of array of integer", false);
  Bad("record x: integer end", false);
  Bad("pointer to R", false);
  Bad("pointer to integer", true);
  Once("record x: integer; x: char end", true);
  Once("record a: array of char end", true);
  Once("procedure (a: integer): R", false);
  Bad("v.T", false);
  Bad("abs.T", false);
  Bad("R.x", false);
  Once("record a, b: K end", true);
  assert(Types.MemberCount(ty, CheckType.Resolve(c, root, true)) = 0);
  assert(Diag.Errors(d) = 1);
  Once("record a, b: Undeclared end", true);
  Once("procedure (a: integer; a: char)", false);
  Once("procedure (a, b: Undeclared)", false);

  Out.String("CheckTypeTest: OK"); Out.Ln
end CheckTypeTest.
