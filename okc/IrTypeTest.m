(*@ module: IrTypeTest
    kind: test
    purpose: Тесты контракта IrType.
*)
module IrTypeTest;

import IrBuf, IrType, Out, Strings, Types;

var
  ty: Types.Table;
  b: IrBuf.Buf;
  s: array 256 of char;
  bad, rec, arr, open, open2, ptr, str, proc: integer;

(*@ purpose: Проверить, что текст b равен want; затем очистить b.
    modifies: bad, b^, io
*)
procedure Expect(want: array of char);
begin
  IrBuf.Get(b, s);
  if s # want then
    Out.String("got ["); Out.String(s); Out.String("] want ["); Out.String(want);
    Out.String("]"); Out.Ln; inc(bad)
  end;
  IrBuf.Clear(b)
end Expect;

(*@ purpose: Проверить, что текст b -- строка want с переводом строки; затем очистить b.
    modifies: bad, b^, io
*)
procedure ExpectLine(want: array of char);
  var w: array 256 of char; nl: array 2 of char;
begin
  copy(want, w); nl[0] := 0AX; nl[1] := 0X;
  Strings.Append(nl, w);
  Expect(w)
end ExpectLine;

begin
  bad := 0;
  ty := Types.New(); b := IrBuf.New();
  rec := Types.Make(ty, Types.KRecord, Types.NoType, 0);
  Types.AddMember(ty, rec, 0, Types.TInt, 1);
  Types.AddMember(ty, rec, 1, Types.TBool, 0);
  arr := Types.Make(ty, Types.KArray, Types.TChar, 8);
  arr := Types.Make(ty, Types.KArray, arr, 3);
  open := Types.Make(ty, Types.KArray, Types.TChar, Types.Open);
  open2 := Types.Make(ty, Types.KArray, open, Types.Open);
  ptr := Types.Make(ty, Types.KPointer, rec, 0);
  str := Types.Make(ty, Types.TString, Types.NoType, 3);
  proc := Types.Make(ty, Types.KProc, Types.NoType, 0);
  Types.AddMember(ty, rec, 2, arr, 0);
  (* скаляры *)
  IrType.Mem(b, ty, Types.TBool); Expect("i8");
  IrType.Val(b, ty, Types.TBool); Expect("i1");
  IrType.Mem(b, ty, Types.TChar); Expect("i8");
  IrType.Mem(b, ty, Types.TInt); Expect("i32");
  IrType.Mem(b, ty, Types.TSet); Expect("i32");
  IrType.Mem(b, ty, Types.TLong); Expect("i64");
  IrType.Mem(b, ty, Types.TReal); Expect("float");
  IrType.Mem(b, ty, Types.TLongReal); Expect("double");
  IrType.Mem(b, ty, Types.TNil); Expect("ptr");
  IrType.Mem(b, ty, ptr); Expect("ptr");
  IrType.Mem(b, ty, proc); Expect("ptr");
  IrType.Arg(b, ty, Types.TChar); Expect("i8 zeroext");
  IrType.Arg(b, ty, Types.TBool); Expect("i1 zeroext");
  IrType.Arg(b, ty, Types.TInt); Expect("i32");
  (* составные *)
  IrType.Mem(b, ty, arr); Expect("[3 x [8 x i8]]");
  IrType.Mem(b, ty, rec); IrBuf.Char(b, " "); IrBuf.Int(b, rec); Expect("%T.10 10");
  IrType.Mem(b, ty, str); Expect("[4 x i8]");
  IrType.Val(b, ty, arr); Expect("ptr");
  IrType.Val(b, ty, str); Expect("ptr");
  IrType.Define(b, ty, rec); ExpectLine("%T.10 = type { i32, i8, [3 x [8 x i8]] }");
  IrType.DefineAll(b, ty, 1); ExpectLine("%T.10 = type { i32, i8, [3 x [8 x i8]] }");
  (* свойства *)
  assert(IrType.IsScalar(ty, ptr) & ~IrType.IsScalar(ty, rec) & ~IrType.IsScalar(ty, str));
  assert(IrType.IsOpen(ty, open) & ~IrType.IsOpen(ty, arr));
  assert(IrType.OpenDims(ty, open2) = 2);
  assert(IrType.OpenDims(ty, open) = 1);
  assert(IrType.OpenDims(ty, arr) = 0);
  if bad = 0 then Out.String("IrTypeTest: OK") else Out.String("IrTypeTest: FAILED") end;
  Out.Ln
end IrTypeTest.
