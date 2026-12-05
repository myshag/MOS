(*@ module: Predef
    kind: lib
    purpose: Заполнить Universe предописанными типами, константами и встроенными процедурами.
    note: Типы: boolean char integer longint real longreal set. Константы true и false (тип
      boolean, значения 1 и 0, Aux = 1 -- значение известно). Встроенные процедуры и функции --
      объекты вида OBuiltin, номер встроенной в поле Aux: процедуры BAssert ... BSend,
      функции BAbs ... BAccept; операции каналов -- BChannel, BSend, BReceive ...
      BAccept. Типы встроенных не задаются: проверка их вызовов -- в проверяющих
      модулях. Таблицы n и s должны быть новыми, а s -- без объектов.
*)
module Predef;

import Names, Symbols, Types;

const
  BAssert* = 1; BCopy* = 2; BDec* = 3; BHalt* = 4; BInc* = 5; BIncl* = 6; BExcl* = 7;
  BNew* = 8; BDispose* = 9; BChannel* = 10; BSend* = 11;
  BAbs* = 12; BCap* = 13; BChr* = 14; BEntier* = 15; BLen* = 16; BLong* = 17;
  BMax* = 18; BMin* = 19; BOdd* = 20; BOrd* = 21; BShort* = 22; BAsh* = 23;
  BReceive* = 24; BClosed* = 25; BConnect* = 26; BAccept* = 27;
  MaxBuiltin* = 27;

(*@ purpose: Добавить в Universe объект вида kind с именем text, типом ty и значением v.
    pre 20: (n # nil) & (s # nil)
    pre 21: Names.CanIntern(n, text)
    pre 22: Symbols.ObjCount(s) < Symbols.MaxObjects
    modifies: n^, s^
    example: Add(n, s, "integer", Symbols.OType, Types.TInt, 0)
*)
procedure Add(n: Names.Table; s: Symbols.Table; text: array of char; kind, ty: integer;
    v: longint);
  var o: integer;
begin
  assert((n # nil) & (s # nil), 20);
  assert(Names.CanIntern(n, text), 21);
  assert(Symbols.ObjCount(s) < Symbols.MaxObjects, 22);
  o := Symbols.Add(s, Symbols.Universe, kind, Names.Intern(n, text), ty);
  if kind = Symbols.OBuiltin then Symbols.Set(s, o, Symbols.FAux, v)
  else
    Symbols.Set(s, o, Symbols.FValue, v);
    if kind = Symbols.OConst then Symbols.Set(s, o, Symbols.FAux, 1) end
  end
end Add;

(*@ purpose: Добавить в Universe типы boolean, char, integer, longint, real, longreal, set и
      константы true и false.
    pre 20: (n # nil) & (s # nil)
    modifies: n^, s^
    example: после вызова Find в Universe имени integer даёт объект-тип Types.TInt
*)
procedure AddTypes(n: Names.Table; s: Symbols.Table);
begin
  assert((n # nil) & (s # nil), 20);
  Add(n, s, "boolean", Symbols.OType, Types.TBool, 0);
  Add(n, s, "char", Symbols.OType, Types.TChar, 0);
  Add(n, s, "integer", Symbols.OType, Types.TInt, 0);
  Add(n, s, "longint", Symbols.OType, Types.TLong, 0);
  Add(n, s, "real", Symbols.OType, Types.TReal, 0);
  Add(n, s, "longreal", Symbols.OType, Types.TLongReal, 0);
  Add(n, s, "set", Symbols.OType, Types.TSet, 0);
  Add(n, s, "true", Symbols.OConst, Types.TBool, 1);
  Add(n, s, "false", Symbols.OConst, Types.TBool, 0)
end AddTypes;

(*@ purpose: Добавить в Universe встроенные процедуры и функции.
    pre 20: (n # nil) & (s # nil)
    modifies: n^, s^
    example: после вызова Find в Universe имени len даёт OBuiltin с Aux = BLen
*)
procedure AddBuiltins(n: Names.Table; s: Symbols.Table);
  const B = Symbols.OBuiltin;
begin
  assert((n # nil) & (s # nil), 20);
  Add(n, s, "assert", B, 0, BAssert); Add(n, s, "copy", B, 0, BCopy);
  Add(n, s, "dec", B, 0, BDec); Add(n, s, "halt", B, 0, BHalt);
  Add(n, s, "inc", B, 0, BInc); Add(n, s, "incl", B, 0, BIncl);
  Add(n, s, "excl", B, 0, BExcl); Add(n, s, "new", B, 0, BNew);
  Add(n, s, "dispose", B, 0, BDispose); Add(n, s, "channel", B, 0, BChannel);
  Add(n, s, "send", B, 0, BSend); Add(n, s, "receive", B, 0, BReceive);
  Add(n, s, "closed", B, 0, BClosed); Add(n, s, "connect", B, 0, BConnect);
  Add(n, s, "accept", B, 0, BAccept);
  Add(n, s, "abs", B, 0, BAbs); Add(n, s, "cap", B, 0, BCap);
  Add(n, s, "chr", B, 0, BChr); Add(n, s, "entier", B, 0, BEntier);
  Add(n, s, "len", B, 0, BLen); Add(n, s, "long", B, 0, BLong);
  Add(n, s, "max", B, 0, BMax); Add(n, s, "min", B, 0, BMin);
  Add(n, s, "odd", B, 0, BOdd); Add(n, s, "ord", B, 0, BOrd);
  Add(n, s, "short", B, 0, BShort); Add(n, s, "ash", B, 0, BAsh)
end AddBuiltins;

(*@ purpose: Заполнить область Universe таблицы s предописанными именами из таблицы имён n.
    pre 20: (n # nil) & (s # nil)
    pre 21: Symbols.First(s, Symbols.Universe) = Symbols.NoObj
    pre 22: Names.Count(n) = 0
    modifies: n^, s^
    example: после Install(n, s) Lookup(s, Universe, Find(n, "integer")) -- объект-тип
*)
procedure Install*(n: Names.Table; s: Symbols.Table);
begin
  assert((n # nil) & (s # nil), 20);
  assert(Symbols.First(s, Symbols.Universe) = Symbols.NoObj, 21);
  assert(Names.Count(n) = 0, 22);
  AddTypes(n, s);
  AddBuiltins(n, s)
end Install;

end Predef.
