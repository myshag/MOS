(*@ module: RpnMain
    kind: main
    purpose: Командная строка: rpn "3 4 +" печатает значение выражения.
      Код возврата: 0 -- успех, 1 -- ошибка в выражении, 2 -- неверный вызов.
*)
MODULE RpnMain;

IMPORT Args, Err, Out, Rpn;

VAR
  expr: ARRAY 256 OF CHAR;
  value, err: INTEGER;

BEGIN
  IF Args.argc # 2 THEN
    Err.String('usage: rpn "EXPR"'); Err.Ln;
    HALT(2)
  END;
  Args.GetArg(1, expr);
  Rpn.Eval(expr, value, err);
  IF err = Rpn.ok THEN
    Out.Int(value, 0); Out.Ln
  ELSE
    Err.String("error "); Err.Int(err, 0); Err.Ln;
    HALT(1)
  END
END RpnMain.
