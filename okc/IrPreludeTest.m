(*@ module: IrPreludeTest
    kind: test
    purpose: Тесты контракта IrPrelude (корректность текста IR проверяет llvm-as в
      сквозных тестах).
*)
module IrPreludeTest;

import IrBuf, IrPrelude, Out;

var
  b: IrBuf.Buf;
  s: array 31 of char;

begin
  b := IrBuf.New();
  IrPrelude.Write(b, nil, {});
  assert(IrBuf.Length(b) > 1000);
  IrBuf.Get(b, s);
  assert(s = 'target datalayout = "e-i64:64"');
  Out.String("IrPreludeTest: OK"); Out.Ln
end IrPreludeTest.
