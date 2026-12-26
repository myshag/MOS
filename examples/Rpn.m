(*@ module: Rpn
    kind: lib
    purpose: Вычисление целочисленных выражений в обратной польской записи.
*)
module Rpn;

import IntMath, IntStack;

const
  ok* = 0;            (* успех *)
  errSyntax* = 1;     (* недопустимый символ, пустое выражение или лишние операнды *)
  errUnderflow* = 2;  (* операции не хватает операндов *)
  errOverflow* = 3;   (* глубина стека превысила IntStack.Capacity *)
  errDivZero* = 4;    (* деление на ноль *)
  errRange* = 5;      (* число или результат вне диапазона integer *)

(*@ purpose: Вычислить a op b с контролем диапазона.
    pre 20: (op = "+") or (op = "-") or (op = "*") or (op = "/")
    post 60: (err = ok) or (r = 0)
    modifies: r, err
*)
procedure Compute(op: char; a, b: integer; var r, err: integer);
  var x: longint;
begin
  assert((op = "+") or (op = "-") or (op = "*") or (op = "/"), 20);
  r := 0; err := ok; x := 0;
  if (op = "/") & (b = 0) then
    err := errDivZero
  else
    case op of
      "+": x := long(a) + b
    | "-": x := long(a) - b
    | "*": x := long(a) * b
    | "/": x := long(a) div b
    else assert(false, 120)
    end;
    if IntMath.FitsInt(x) then r := short(x) else err := errRange end
  end;
  assert((err = ok) or (r = 0), 60)
end Compute;

(*@ purpose: Применить операцию op к двум верхним элементам стека s.
    pre 20: s # nil
    post -: err = ok => два верхних элемента заменены результатом операции
    modifies: s^, err
*)
procedure ApplyOp(op: char; s: IntStack.Stack; var err: integer);
  var a, b, r: integer;
begin
  assert(s # nil, 20);
  err := ok;
  if (op # "+") & (op # "-") & (op # "*") & (op # "/") then
    err := errSyntax
  elsif IntStack.Size(s) < 2 then
    err := errUnderflow
  else
    IntStack.Pop(s, b);
    IntStack.Pop(s, a);
    Compute(op, a, b, r, err);
    if err = ok then IntStack.Push(s, r) end
  end
end ApplyOp;

(*@ purpose: Разобрать десятичное число с позиции i и положить его на стек s.
    pre 20: s # nil
    pre 21: (i >= 0) & (i < len(expr))
    pre 22: (expr[i] >= "0") & (expr[i] <= "9")
    old oldI: i
    post 60: i > oldI
    post 61: i <= len(expr)
    post -: err = ok => на вершине s число из цифр expr[oldI..i)
    modifies: s^, i, err
*)
procedure PushNumber(expr: array of char; s: IntStack.Stack; var i, err: integer);
  var oldI: integer; num: longint;
begin
  assert(s # nil, 20);
  assert((i >= 0) & (i < len(expr)), 21);
  assert((expr[i] >= "0") & (expr[i] <= "9"), 22);
  oldI := i;
  num := 0; err := ok;
  (*@ invariant -: num = число из цифр expr[oldI..i) либо num > max(integer)
      variant: len(expr) - i
  *)
  while (i < len(expr)) & (expr[i] >= "0") & (expr[i] <= "9") do
    if num <= max(integer) then
      num := num * 10 + (ord(expr[i]) - ord("0"))
    end;
    inc(i)
  end;
  if num > max(integer) then
    err := errRange
  elsif IntStack.IsFull(s) then
    err := errOverflow
  else
    IntStack.Push(s, short(num))
  end;
  assert(i > oldI, 60);
  assert(i <= len(expr), 61)
end PushNumber;

(*@ purpose: Вычислить выражение expr в обратной польской записи.
      Лексемы: десятичные числа без знака и операции + - * /,
      разделитель -- пробел. Деление -- div (округление к минус бесконечности).
    post 60: (err >= ok) & (err <= errRange)
    post 61: (err = ok) or (value = 0)
    post -: err = ok => value = значение выражения expr
    modifies: value, err
    example: Eval("3 4 +") => value = 7, err = ok
    example: Eval("2 3 4 * +") => value = 14, err = ok
    example: Eval("1 +") => err = errUnderflow
    example: Eval("1 0 /") => err = errDivZero
    example: Eval("") => err = errSyntax
*)
procedure Eval*(expr: array of char; var value, err: integer);
  var s: IntStack.Stack; i: integer; c: char;
begin
  s := IntStack.New();
  i := 0; value := 0; err := ok;
  (*@ invariant -: s хранит результаты вычисления лексем из expr[0..i)
      variant: len(expr) - i
  *)
  while (err = ok) & (i < len(expr)) & (expr[i] # 0X) do
    c := expr[i];
    if c = " " then
      inc(i)
    elsif (c >= "0") & (c <= "9") then
      PushNumber(expr, s, i, err)
    else
      ApplyOp(c, s, err);
      inc(i)
    end
  end;
  if err = ok then
    if IntStack.Size(s) = 1 then IntStack.Pop(s, value) else err := errSyntax end
  end;
  assert((err >= ok) & (err <= errRange), 60);
  assert((err = ok) or (value = 0), 61)
end Eval;

end Rpn.
