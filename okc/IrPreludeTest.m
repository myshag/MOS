(*@ module: IrPreludeTest
    kind: test
    purpose: Тесты контракта IrPrelude (корректность текста IR проверяет llvm-as в
      сквозных тестах).
*)
module IrPreludeTest;

import IrBuf, IrPrelude, Out;

var
  b: IrBuf.Buf;
  s: array 38 of char;

begin
  b := IrBuf.New();
  IrPrelude.Write(b, nil, {});
  assert(IrBuf.Length(b) > 1000);
  IrBuf.Get(b, s);
  assert(s = "declare void @okc_trap(i32, i32, ptr,");
  Out.String("IrPreludeTest: OK"); Out.Ln
end IrPreludeTest.
