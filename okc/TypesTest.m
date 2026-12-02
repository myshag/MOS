(*@ module: TypesTest
    kind: test
    purpose: Тесты контракта Types.
*)
module TypesTest;

import Out, Types;

var
  t: Types.Table;
  a, r, p, q, s, i: integer;

begin
  t := Types.New();
  assert(Types.Count(t) = 10);

  (* базовые типы *)
  for i := 1 to 9 do
    assert(Types.Kind(t, i) = i);
    assert(Types.Base(t, i) = Types.NoType);
    assert(Types.MemberCount(t, i) = 0)
  end;

  (* массивы *)
  a := Types.Make(t, Types.KArray, Types.TChar, 8);
  assert(a = 10);
  assert((Types.Kind(t, a) = Types.KArray) & (Types.Base(t, a) = Types.TChar));
  assert(Types.Len(t, a) = 8);
  q := Types.Make(t, Types.KArray, Types.TInt, Types.Open);
  assert(Types.Len(t, q) = Types.Open);

  (* запись с полями *)
  r := Types.Make(t, Types.KRecord, Types.NoType, 0);
  assert(Types.MemberCount(t, r) = 0);
  assert(Types.FindMember(t, r, 7) = -1);
  Types.AddMember(t, r, 7, Types.TInt, 0);
  Types.AddMember(t, r, 8, a, 1);
  Types.AddMember(t, r, 9, Types.TBool, 0);
  assert(Types.MemberCount(t, r) = 3);
  assert((Types.MemberName(t, r, 0) = 7) & (Types.MemberType(t, r, 0) = Types.TInt));
  assert((Types.MemberName(t, r, 1) = 8) & (Types.MemberType(t, r, 1) = a));
  assert(Types.MemberFlag(t, r, 1) = 1);
  assert(Types.MemberFlag(t, r, 2) = 0);
  assert(Types.FindMember(t, r, 7) = 0);
  assert(Types.FindMember(t, r, 9) = 2);
  assert(Types.FindMember(t, r, 10) = -1);

  (* указатель на запись *)
  p := Types.Make(t, Types.KPointer, r, 0);
  assert((Types.Kind(t, p) = Types.KPointer) & (Types.Base(t, p) = r));

  (* процедурный тип: параметры и результат; одинаковые имена допустимы *)
  s := Types.Make(t, Types.KProc, Types.TInt, 0);
  Types.AddMember(t, s, 1, Types.TInt, 0);
  Types.AddMember(t, s, 1, p, 1);
  assert(Types.MemberCount(t, s) = 2);
  assert((Types.MemberType(t, s, 1) = p) & (Types.MemberFlag(t, s, 1) = 1));
  s := Types.Make(t, Types.KProc, Types.NoType, 0);
  assert(Types.Base(t, s) = Types.NoType);

  (* строка *)
  s := Types.Make(t, Types.TString, Types.NoType, 5);
  assert((Types.Kind(t, s) = Types.TString) & (Types.Len(t, s) = 5));

  (* различные записи -- различные типы, члены независимы *)
  q := Types.Make(t, Types.KRecord, Types.NoType, 0);
  assert(q # r);
  assert(Types.MemberCount(t, q) = 0);

  (* ёмкость *)
  assert(Types.CanMake(t, 0));
  assert(~Types.CanMake(t, Types.MaxMembers));

  Out.String("TypesTest: OK"); Out.Ln
end TypesTest.
