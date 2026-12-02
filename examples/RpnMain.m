(*@ module: RpnMain
    kind: main
    purpose: Командная строка: rpn "3 4 +" печатает значение выражения.
      Код возврата: 0 -- успех, 1 -- ошибка в выражении, 2 -- неверный вызов.
*)
module RpnMain;

import Args, Err, Out, Rpn;

var
  expr: array 256 of char;
  value, err: integer;

begin
  if Args.argc # 2 then
    Err.String('usage: rpn "EXPR"'); Err.Ln;
    halt(2)
  end;
  Args.GetArg(1, expr);
  Rpn.Eval(expr, value, err);
  if err = Rpn.ok then
    Out.Int(value, 0); Out.Ln
  else
    Err.String("error "); Err.Int(err, 0); Err.Ln;
    halt(1)
  end
end RpnMain.
