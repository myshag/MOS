(*@ module: PredefTest
    kind: test
    purpose: Тесты контракта Predef.
*)
module PredefTest;

import Names, Out, Predef, Symbols, Types;

var
  n: Names.Table;
  s: Symbols.Table;

(*@ purpose: Проверить, что имя text в Universe -- объект вида kind с типом ty и полем field = v.
    modifies: -
*)
procedure Is(text: array of char; kind, ty, field: integer; v: longint);
  var o: integer;
begin
  o := Symbols.Find(s, Symbols.Universe, Names.Find(n, text));
  assert(o # Symbols.NoObj);
  assert(Symbols.Get(s, o, Symbols.FKind) = kind);
  assert(Symbols.Get(s, o, Symbols.FType) = ty);
  assert(Symbols.Get(s, o, field) = v)
end Is;

begin
  n := Names.New();
  s := Symbols.New();
  Predef.Install(n, s);
  Is("boolean", Symbols.OType, Types.TBool, Symbols.FKind, Symbols.OType);
  Is("char", Symbols.OType, Types.TChar, Symbols.FKind, Symbols.OType);
  Is("integer", Symbols.OType, Types.TInt, Symbols.FKind, Symbols.OType);
  Is("longint", Symbols.OType, Types.TLong, Symbols.FKind, Symbols.OType);
  Is("real", Symbols.OType, Types.TReal, Symbols.FKind, Symbols.OType);
  Is("longreal", Symbols.OType, Types.TLongReal, Symbols.FKind, Symbols.OType);
  Is("set", Symbols.OType, Types.TSet, Symbols.FKind, Symbols.OType);
  Is("true", Symbols.OConst, Types.TBool, Symbols.FValue, 1);
  Is("false", Symbols.OConst, Types.TBool, Symbols.FValue, 0);
  Is("assert", Symbols.OBuiltin, 0, Symbols.FAux, Predef.BAssert);
  Is("short", Symbols.OBuiltin, 0, Symbols.FAux, Predef.BShort);
  Is("ash", Symbols.OBuiltin, 0, Symbols.FAux, Predef.BAsh);
  Is("len", Symbols.OBuiltin, 0, Symbols.FAux, Predef.BLen);
  Is("max", Symbols.OBuiltin, 0, Symbols.FAux, Predef.BMax);
  Is("send", Symbols.OBuiltin, 0, Symbols.FAux, Predef.BSend);
  Is("accept", Symbols.OBuiltin, 0, Symbols.FAux, Predef.BAccept);
  assert(Names.Find(n, "shortint") = -1);
  assert(Names.Find(n, "loop") = -1);
  Out.String("PredefTest: OK"); Out.Ln
end PredefTest.
