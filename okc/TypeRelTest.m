(*@ module: TypeRelTest
    kind: test
    purpose: Тесты контракта TypeRel.
*)
module TypeRelTest;

import Out, TypeRel, Types;

const
  Int = Types.TInt; Long = Types.TLong; Real = Types.TReal; LReal = Types.TLongReal;
  Chr = Types.TChar; Bool = Types.TBool; Set = Types.TSet; Nil = Types.TNil;

var
  t: Types.Table;
  a8, a8b, a9, open, openInt, open2, m34, rec, ptr, p1, p2, p3, p4, str1, str3, str9: integer;
  lrec, lin, lpair, larr, lopen, prec: integer;

begin
  t := Types.New();

  (* числа *)
  assert(TypeRel.IsInteger(t, Int) & TypeRel.IsInteger(t, Long) & ~TypeRel.IsInteger(t, Real));
  assert(TypeRel.IsNumeric(t, LReal) & ~TypeRel.IsNumeric(t, Chr) & ~TypeRel.IsNumeric(t, Set));
  assert(TypeRel.IsReal(t, Real) & TypeRel.IsReal(t, LReal) & ~TypeRel.IsReal(t, Long));
  assert(TypeRel.Common(t, Int, Real) = Real);
  assert(TypeRel.Common(t, Long, Int) = Long);
  assert(TypeRel.Common(t, Int, Int) = Int);
  assert(TypeRel.Common(t, Int, Chr) = Types.NoType);
  assert(TypeRel.Common(t, Bool, Bool) = Types.NoType);

  (* составные типы *)
  a8 := Types.Make(t, Types.KArray, Chr, 8);
  a8b := Types.Make(t, Types.KArray, Chr, 8);
  a9 := Types.Make(t, Types.KArray, Chr, 9);
  open := Types.Make(t, Types.KArray, Chr, Types.Open);
  openInt := Types.Make(t, Types.KArray, Int, Types.Open);
  rec := Types.Make(t, Types.KRecord, Types.NoType, 0);
  ptr := Types.Make(t, Types.KPointer, rec, 0);
  str1 := Types.Make(t, Types.TString, Types.NoType, 1);
  str3 := Types.Make(t, Types.TString, Types.NoType, 3);
  str9 := Types.Make(t, Types.TString, Types.NoType, 9);
  assert(TypeRel.IsCharArray(t, a8) & TypeRel.IsCharArray(t, open));
  assert(~TypeRel.IsCharArray(t, openInt) & ~TypeRel.IsCharArray(t, Chr));

  (* совпадение *)
  assert(TypeRel.Same(t, Int, Int) & ~TypeRel.Same(t, Int, Long));
  assert(TypeRel.Same(t, a8, a8) & ~TypeRel.Same(t, a8, a8b) & ~TypeRel.Same(t, a8, a9));
  assert(TypeRel.Same(t, open, Types.Make(t, Types.KArray, Chr, Types.Open)));
  assert(~TypeRel.Same(t, a8, open));
  assert(~TypeRel.Same(t, rec, Types.Make(t, Types.KRecord, Types.NoType, 0)));
  p1 := Types.Make(t, Types.KProc, Int, 0);
  Types.AddMember(t, p1, 1, Int, 0);
  p2 := Types.Make(t, Types.KProc, Int, 0);
  Types.AddMember(t, p2, 2, Int, 0);
  p3 := Types.Make(t, Types.KProc, Int, 0);
  Types.AddMember(t, p3, 1, Int, 1);
  p4 := Types.Make(t, Types.KProc, Types.NoType, 0);
  Types.AddMember(t, p4, 1, Int, 0);
  assert(TypeRel.Same(t, p1, p2));
  assert(~TypeRel.Same(t, p1, p3));
  assert(~TypeRel.Same(t, p1, p4));
  assert(~TypeRel.Same(t, p1, Int));

  (* присваивание *)
  assert(TypeRel.Assignable(t, Int, Int) & TypeRel.Assignable(t, Long, Int));
  assert(TypeRel.Assignable(t, Real, Long) & TypeRel.Assignable(t, LReal, Int));
  assert(~TypeRel.Assignable(t, Int, Long) & ~TypeRel.Assignable(t, Long, Real));
  assert(~TypeRel.Assignable(t, Int, Chr) & ~TypeRel.Assignable(t, Chr, Int));
  assert(TypeRel.Assignable(t, ptr, Nil) & TypeRel.Assignable(t, p1, Nil));
  assert(~TypeRel.Assignable(t, rec, Nil) & ~TypeRel.Assignable(t, Int, Nil));
  assert(TypeRel.Assignable(t, a8, str3) & TypeRel.Assignable(t, a8, str1));
  assert(~TypeRel.Assignable(t, a8, str9) & ~TypeRel.Assignable(t, open, str1));
  assert(TypeRel.Assignable(t, Chr, str1) & ~TypeRel.Assignable(t, Chr, str3));
  assert(~TypeRel.Assignable(t, a8, a9) & ~TypeRel.Assignable(t, a8, a8b));
  assert(TypeRel.Assignable(t, Bool, Bool) & ~TypeRel.Assignable(t, Bool, Int));

  (* аргументы *)
  assert(TypeRel.ArgOK(t, open, a8, false) & TypeRel.ArgOK(t, open, a9, true));
  assert(~TypeRel.ArgOK(t, openInt, a8, false));
  assert(TypeRel.ArgOK(t, open, str3, false) & ~TypeRel.ArgOK(t, open, str3, true));
  assert(~TypeRel.ArgOK(t, openInt, str3, false));
  assert(TypeRel.ArgOK(t, Real, Int, false) & ~TypeRel.ArgOK(t, Real, Int, true));
  assert(TypeRel.ArgOK(t, Int, Int, true));
  assert(~TypeRel.ArgOK(t, a8, a8b, true) & TypeRel.ArgOK(t, a8, a8, true));
  (* многомерные открытые массивы *)
  open2 := Types.Make(t, Types.KArray, openInt, Types.Open);
  m34 := Types.Make(t, Types.KArray, Types.Make(t, Types.KArray, Int, 4), 3);
  assert(TypeRel.ArgOK(t, open2, m34, true) & ~TypeRel.ArgOK(t, openInt, m34, false));
  assert(TypeRel.ArgOK(t, open2, open2, true) & ~TypeRel.ArgOK(t, open2, openInt, true));
  assert(~TypeRel.ArgOK(t, open2, Types.Make(t, Types.KArray, a8, 3), true));

  (* сравнение *)
  assert(TypeRel.Comparable(t, Int, Real, true) & TypeRel.Comparable(t, Chr, Chr, true));
  assert(TypeRel.Comparable(t, a8, str3, true) & TypeRel.Comparable(t, open, a8, false));
  assert(TypeRel.Comparable(t, Chr, str1, false) & TypeRel.Comparable(t, str1, Chr, true));
  assert(~TypeRel.Comparable(t, Chr, str3, false));
  assert(~TypeRel.Comparable(t, Int, Chr, false) & ~TypeRel.Comparable(t, Bool, Bool, true));
  assert(TypeRel.Comparable(t, Bool, Bool, false) & TypeRel.Comparable(t, Set, Set, false));
  assert(TypeRel.Comparable(t, ptr, Nil, false) & TypeRel.Comparable(t, Nil, ptr, false));
  assert(~TypeRel.Comparable(t, ptr, Int, false) & ~TypeRel.Comparable(t, ptr, ptr, true));
  assert(TypeRel.Comparable(t, ptr, ptr, false));

  (* линейные типы (PROCESSES.md, раздел 3) *)
  lrec := Types.Make(t, Types.KRecord, Types.NoType, 0);
  lin := Types.Make(t, Types.KPointer, lrec, Types.Linear);
  Types.AddMember(t, lrec, 1, Int, 0); Types.AddMember(t, lrec, 2, lin, 0);
  lpair := Types.Make(t, Types.KRecord, Types.NoType, 0);
  Types.AddMember(t, lpair, 1, a8, 0); Types.AddMember(t, lpair, 2, lin, 0);
  larr := Types.Make(t, Types.KArray, lin, 4);
  lopen := Types.Make(t, Types.KArray, lin, Types.Open);
  prec := Types.Make(t, Types.KRecord, Types.NoType, 0);
  Types.AddMember(t, prec, 1, ptr, 0);
  assert(TypeRel.IsLinearPtr(t, lin) & ~TypeRel.IsLinearPtr(t, ptr));
  assert(TypeRel.IsLinear(t, lin) & TypeRel.IsLinear(t, lrec) & TypeRel.IsLinear(t, larr));
  assert(TypeRel.IsLinear(t, lpair) & ~TypeRel.IsLinear(t, ptr) & ~TypeRel.IsLinear(t, a8));
  assert(~TypeRel.IsLinearAggregate(t, lin) & TypeRel.IsLinearAggregate(t, lpair));
  assert(TypeRel.Transferable(t, lrec) & TypeRel.Transferable(t, lpair));
  assert(TypeRel.Transferable(t, m34) & TypeRel.Transferable(t, lin));
  assert(~TypeRel.Transferable(t, ptr) & ~TypeRel.Transferable(t, prec));
  assert(~TypeRel.Transferable(t, p1));
  assert(TypeRel.Assignable(t, lin, lin) & TypeRel.Assignable(t, lin, Nil));
  assert(~TypeRel.Assignable(t, lpair, lpair) & ~TypeRel.Assignable(t, larr, larr));
  assert(~TypeRel.Assignable(t, ptr, lin) & ~TypeRel.Assignable(t, lin, ptr));
  assert(TypeRel.ArgOK(t, lin, lin, false) & TypeRel.ArgOK(t, lpair, lpair, true));
  assert(~TypeRel.ArgOK(t, lpair, lpair, false) & ~TypeRel.ArgOK(t, lopen, larr, false));
  assert(TypeRel.ArgOK(t, lopen, larr, true));
  assert(TypeRel.Comparable(t, lin, Nil, false) & TypeRel.Comparable(t, Nil, lin, false));
  assert(~TypeRel.Comparable(t, lin, lin, false));

  Out.String("TypeRelTest: OK"); Out.Ln
end TypeRelTest.
