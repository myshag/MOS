(*@ module: Stack
    kind: main
    purpose: Переполнение стека в ядре: отказ страницы в сторожевой области под стеком --
      ловушка stack overflow (на Linux здесь SIGSEGV).
*)
module Stack;

import Out;

var top: array 1 of integer;

(*@ purpose: Спуститься на n уровней; у каждого уровня -- свой массив b в стеке.
    variant: n
    modifies: -
    example: Down(top, 3) = 0
*)
procedure Down(var a: array of integer; n: integer): integer;
  var b: array 16 of integer; r: integer;
begin
  b[0] := a[0];
  if n = 0 then r := b[0] else r := Down(b, n - 1) + a[0] end;
  return r
end Down;

begin
  Out.String("before"); Out.Ln;
  Out.Int(Down(top, 3), 0); Out.Ln;
  Out.Int(Down(top, 100000000), 0); Out.Ln
end Stack.
