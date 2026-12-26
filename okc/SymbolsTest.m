(*@ module: SymbolsTest
    kind: test
    purpose: Тесты контракта Symbols.
*)
module SymbolsTest;

import Out, Symbols;

var
  t: Symbols.Table;
  m, p, a, b, c, d: integer;

begin
  t := Symbols.New();
  assert((Symbols.ObjCount(t) = 1) & (Symbols.ScopeCount(t) = 2));
  assert(Symbols.First(t, Symbols.Universe) = Symbols.NoObj);
  assert(Symbols.Find(t, Symbols.Universe, 5) = Symbols.NoObj);

  (* предописанные имена в Universe *)
  a := Symbols.Add(t, Symbols.Universe, Symbols.OType, 1, 3);
  b := Symbols.Add(t, Symbols.Universe, Symbols.OBuiltin, 2, 0);
  assert((a = 1) & (b = 2));
  assert(Symbols.Get(t, a, Symbols.FKind) = Symbols.OType);
  assert((Symbols.Get(t, a, Symbols.FName) = 1) & (Symbols.Get(t, a, Symbols.FType) = 3));
  assert(Symbols.Get(t, a, Symbols.FScope) = Symbols.Universe);
  assert(Symbols.First(t, Symbols.Universe) = a);
  assert(Symbols.Get(t, a, Symbols.FNext) = b);
  assert(Symbols.Get(t, b, Symbols.FNext) = Symbols.NoObj);

  (* вложенные области *)
  m := Symbols.NewScope(t, Symbols.Universe);
  p := Symbols.NewScope(t, m);
  assert((m = 2) & (p = 3));
  c := Symbols.Add(t, m, Symbols.OVar, 10, 4);
  d := Symbols.Add(t, p, Symbols.OParam, 11, 4);
  assert(Symbols.Find(t, m, 10) = c);
  assert(Symbols.Find(t, p, 10) = Symbols.NoObj);
  assert(Symbols.Lookup(t, p, 10) = c);
  assert(Symbols.Lookup(t, p, 11) = d);
  assert(Symbols.Lookup(t, m, 11) = Symbols.NoObj);
  assert(Symbols.Lookup(t, p, 1) = a);
  assert(Symbols.Lookup(t, p, 99) = Symbols.NoObj);

  (* затенение: то же имя в более внутренней области *)
  b := Symbols.Add(t, p, Symbols.OVar, 10, 5);
  assert(Symbols.Lookup(t, p, 10) = b);
  assert(Symbols.Lookup(t, m, 10) = c);

  (* изменение полей *)
  Symbols.Set(t, c, Symbols.FValue, 123456789012);
  assert(Symbols.Get(t, c, Symbols.FValue) = 123456789012);
  Symbols.Set(t, c, Symbols.FFlags, Symbols.Exported);
  assert(Symbols.Get(t, c, Symbols.FFlags) = Symbols.Exported);
  Symbols.Set(t, c, Symbols.FAux, 77);
  Symbols.Set(t, c, Symbols.FType, 9);
  assert((Symbols.Get(t, c, Symbols.FAux) = 77) & (Symbols.Get(t, c, Symbols.FType) = 9));
  assert(Symbols.Get(t, c, Symbols.FName) = 10);

  (* порядок добавления в области *)
  assert(Symbols.First(t, m) = c);
  assert(Symbols.Get(t, c, Symbols.FNext) = Symbols.NoObj);

  Out.String("SymbolsTest: OK"); Out.Ln
end SymbolsTest.
