(*@ module: CheckOpsTest
    kind: test
    purpose: Тесты контракта CheckOps.
*)
module CheckOpsTest;

import CheckOps, Out, Scan, Types;

const
  Int = Types.TInt; Long = Types.TLong; Real = Types.TReal; Bool = Types.TBool;
  Chr = Types.TChar; Set = Types.TSet;

var
  t: Types.Table;
  v: longint;
  ptr, rec, str: integer;

(*@ purpose: Проверить Fold целых: результат r.
    modifies: state
*)
procedure F(op: integer; a, b, r: longint);
begin
  assert(CheckOps.Fold(op, false, a, b, v));
  assert(v = r)
end F;

(*@ purpose: Проверить Fold множеств: результат r.
    modifies: state
*)
procedure FS(op: integer; a, b, r: longint);
begin
  assert(CheckOps.Fold(op, true, a, b, v));
  assert(v = r)
end FS;

begin
  t := Types.New();
  rec := Types.Make(t, Types.KRecord, Types.NoType, 0);
  ptr := Types.Make(t, Types.KPointer, rec, 0);
  str := Types.Make(t, Types.TString, Types.NoType, 3);

  (* типы бинарных операций *)
  assert(CheckOps.BinaryType(t, Scan.Plus, Int, Int) = Int);
  assert(CheckOps.BinaryType(t, Scan.Plus, Int, Long) = Long);
  assert(CheckOps.BinaryType(t, Scan.Times, Int, Real) = Real);
  assert(CheckOps.BinaryType(t, Scan.Plus, Set, Set) = Set);
  assert(CheckOps.BinaryType(t, Scan.Minus, Set, Set) = Set);
  assert(CheckOps.BinaryType(t, Scan.Plus, Set, Int) = 0);
  assert(CheckOps.BinaryType(t, Scan.Plus, Chr, Chr) = 0);
  assert(CheckOps.BinaryType(t, Scan.Plus, Bool, Bool) = 0);
  assert(CheckOps.BinaryType(t, Scan.Slash, Real, Int) = Real);
  assert(CheckOps.BinaryType(t, Scan.Slash, Int, Int) = Real);
  assert(CheckOps.BinaryType(t, Scan.Slash, Long, Int) = Real);
  assert(CheckOps.BinaryType(t, Scan.Slash, Chr, Int) = 0);
  assert(CheckOps.BinaryType(t, Scan.Slash, Set, Set) = Set);
  assert(CheckOps.BinaryType(t, Scan.KwDiv, Int, Long) = Long);
  assert(CheckOps.BinaryType(t, Scan.KwMod, Int, Int) = Int);
  assert(CheckOps.BinaryType(t, Scan.KwDiv, Real, Int) = 0);
  assert(CheckOps.BinaryType(t, Scan.And, Bool, Bool) = Bool);
  assert(CheckOps.BinaryType(t, Scan.KwOr, Bool, Int) = 0);
  assert(CheckOps.BinaryType(t, Scan.KwIn, Int, Set) = Bool);
  assert(CheckOps.BinaryType(t, Scan.KwIn, Real, Set) = 0);
  assert(CheckOps.BinaryType(t, Scan.Eql, Int, Real) = Bool);
  assert(CheckOps.BinaryType(t, Scan.Lss, Chr, Chr) = Bool);
  assert(CheckOps.BinaryType(t, Scan.Lss, Bool, Bool) = 0);
  assert(CheckOps.BinaryType(t, Scan.Eql, ptr, Types.TNil) = Bool);
  assert(CheckOps.BinaryType(t, Scan.Eql, str, str) = Bool);
  assert(CheckOps.BinaryType(t, Scan.Eql, ptr, Int) = 0);

  (* унарные *)
  assert(CheckOps.UnaryType(t, Scan.Minus, Int) = Int);
  assert(CheckOps.UnaryType(t, Scan.Plus, Real) = Real);
  assert(CheckOps.UnaryType(t, Scan.Minus, Set) = Set);
  assert(CheckOps.UnaryType(t, Scan.Tilde, Bool) = Bool);
  assert(CheckOps.UnaryType(t, Scan.Tilde, Int) = 0);
  assert(CheckOps.UnaryType(t, Scan.Minus, Bool) = 0);

  (* диапазоны *)
  assert(CheckOps.Fits(t, Int, 2147483647) & ~CheckOps.Fits(t, Int, 2147483648));
  assert(CheckOps.Fits(t, Int, -2147483648) & ~CheckOps.Fits(t, Int, -2147483649));
  assert(CheckOps.Fits(t, Long, max(longint)) & CheckOps.Fits(t, Long, min(longint)));
  assert(CheckOps.Fits(t, Chr, 255) & ~CheckOps.Fits(t, Chr, 256) & ~CheckOps.Fits(t, Chr, -1));
  assert(CheckOps.Fits(t, Bool, 1) & ~CheckOps.Fits(t, Bool, 2));
  assert(CheckOps.Fits(t, Set, 4294967295) & ~CheckOps.Fits(t, Set, 4294967296));

  (* целые *)
  F(Scan.Plus, 2, 3, 5);
  F(Scan.Minus, 2, 3, -1);
  F(Scan.Times, 6, -7, -42);
  F(Scan.KwDiv, 7, 2, 3);
  F(Scan.KwDiv, -7, 2, -4);
  F(Scan.KwMod, -7, 2, 1);
  F(Scan.KwMod, 7, 2, 1);
  assert(~CheckOps.Fold(Scan.KwDiv, false, 1, 0, v));
  assert(~CheckOps.Fold(Scan.KwDiv, false, min(longint), -1, v));
  F(Scan.KwMod, min(longint), -1, 0);
  F(Scan.KwDiv, min(longint), 1, min(longint));
  assert(~CheckOps.Fold(Scan.KwMod, false, 1, 0, v));
  assert(~CheckOps.Fold(Scan.Plus, false, max(longint), 1, v));
  assert(~CheckOps.Fold(Scan.Minus, false, min(longint), 1, v));
  assert(~CheckOps.Fold(Scan.Times, false, max(longint), 2, v));
  assert(~CheckOps.Fold(Scan.Slash, false, 1, 2, v));
  F(Scan.Times, 2147483647, 2147483647, 4611686014132420609);

  (* булевы и отношения *)
  F(Scan.And, 1, 1, 1); F(Scan.And, 1, 0, 0);
  F(Scan.KwOr, 0, 0, 0); F(Scan.KwOr, 0, 1, 1);
  F(Scan.Eql, 3, 3, 1); F(Scan.Neq, 3, 3, 0);
  F(Scan.Lss, 3, 4, 1); F(Scan.Leq, 4, 4, 1);
  F(Scan.Gtr, 3, 4, 0); F(Scan.Geq, 4, 5, 0);

  (* множества *)
  FS(Scan.Plus, 5, 3, 7);
  FS(Scan.Minus, 7, 2, 5);
  FS(Scan.Times, 6, 3, 2);
  FS(Scan.Slash, 5, 3, 6);
  FS(Scan.Plus, 2147483648, 1, 2147483649);
  FS(Scan.Eql, 5, 5, 1); FS(Scan.Neq, 5, 5, 0);
  assert(~CheckOps.Fold(Scan.Plus, true, -1, 0, v));
  F(Scan.KwIn, 3, 8, 1);
  assert(CheckOps.Fold(Scan.KwIn, true, 2, 8, v) & (v = 0));
  assert(CheckOps.Fold(Scan.KwIn, false, 31, 2147483648, v) & (v = 1));
  assert(~CheckOps.Fold(Scan.KwIn, false, 32, 8, v));

  (* унарные *)
  assert(CheckOps.FoldUnary(Scan.Minus, false, 5, v) & (v = -5));
  assert(CheckOps.FoldUnary(Scan.Plus, false, 5, v) & (v = 5));
  assert(CheckOps.FoldUnary(Scan.Tilde, false, 0, v) & (v = 1));
  assert(CheckOps.FoldUnary(Scan.Tilde, false, 1, v) & (v = 0));
  assert(CheckOps.FoldUnary(Scan.Minus, true, 5, v) & (v = 4294967290));
  assert(~CheckOps.FoldUnary(Scan.Minus, false, min(longint), v));
  assert(~CheckOps.FoldUnary(Scan.Times, false, 1, v));

  Out.String("CheckOpsTest: OK"); Out.Ln
end CheckOpsTest.
