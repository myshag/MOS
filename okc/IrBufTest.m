(*@ module: IrBufTest
    kind: test
    purpose: Тесты контракта IrBuf.
*)
module IrBufTest;

import IrBuf, Out;

var
  b, c: IrBuf.Buf;
  s: array 256 of char;
  s3: array 3 of char;
  bad, i: integer;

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
  b := IrBuf.New()
end Expect;

begin
  bad := 0;
  b := IrBuf.New();
  assert(IrBuf.Length(b) = 0);
  IrBuf.Str(b, "ret "); IrBuf.Str(b, "void"); assert(IrBuf.Length(b) = 8);
  Expect("ret void");
  IrBuf.Int(b, 0); IrBuf.Char(b, " "); IrBuf.Int(b, -12); IrBuf.Char(b, " ");
  IrBuf.Int(b, 2147483647);
  Expect("0 -12 2147483647");
  IrBuf.Int(b, min(longint)); IrBuf.Char(b, " "); IrBuf.Int(b, max(longint));
  Expect("-9223372036854775808 9223372036854775807");
  IrBuf.Quoted(b, "a", 1);
  Expect('c"a\00"');
  IrBuf.Quoted(b, 'q"\x', 4);
  Expect('c"q\22\5Cx\00"');
  s[0] := 0AX; s[1] := 0FFX; s[2] := 0X;
  IrBuf.Quoted(b, s, 2);
  Expect('c"\0A\FF\00"');
  IrBuf.Quoted(b, "", 0);
  Expect('c"\00"');
  IrBuf.Str(b, "x"); IrBuf.Ln(b); IrBuf.Str(b, "y");
  assert(IrBuf.Length(b) = 3);
  IrBuf.Get(b, s); assert(s[1] = 0AX);
  b := IrBuf.New();
  (* рост массива *)
  for i := 1 to 5000 do IrBuf.Str(b, "abc") end;
  assert(IrBuf.Length(b) = 15000);
  (* перенос *)
  c := IrBuf.New(); b := IrBuf.New();
  IrBuf.Str(b, "a"); IrBuf.Str(c, "bc"); IrBuf.Move(b, c);
  assert(IrBuf.Length(c) = 0);
  Expect("abc");
  (* усечение *)
  IrBuf.Str(b, "abcdef");
  IrBuf.Get(b, s); assert(s = "abcdef");
  assert(IrBuf.Chunk(b, 2, s3) = 2); assert(s3 = "cd");
  assert(IrBuf.Chunk(b, 4, s3) = 2); assert(s3 = "ef");
  assert(IrBuf.Chunk(b, 6, s3) = 0); assert(s3 = "");
  IrBuf.Clear(b); assert(IrBuf.Length(b) = 0);
  if bad = 0 then Out.String("IrBufTest: OK") else Out.String("IrBufTest: FAILED") end;
  Out.Ln
end IrBufTest.
