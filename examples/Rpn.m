(*@ module: Rpn
    kind: lib
    purpose: Вычисление целочисленных выражений в обратной польской записи.
*)
MODULE Rpn;

IMPORT IntMath, IntStack;

CONST
  ok* = 0;            (* успех *)
  errSyntax* = 1;     (* недопустимый символ, пустое выражение или лишние операнды *)
  errUnderflow* = 2;  (* операции не хватает операндов *)
  errOverflow* = 3;   (* глубина стека превысила IntStack.Capacity *)
  errDivZero* = 4;    (* деление на ноль *)
  errRange* = 5;      (* число или результат вне диапазона INTEGER *)

(*@ purpose: Вычислить a op b с контролем диапазона.
    pre 20: (op = "+") OR (op = "-") OR (op = "*") OR (op = "/")
    post 60: (err = ok) OR (r = 0)
    modifies: r, err
*)
PROCEDURE Compute(op: CHAR; a, b: INTEGER; VAR r, err: INTEGER);
  VAR x: LONGINT;
BEGIN
  ASSERT((op = "+") OR (op = "-") OR (op = "*") OR (op = "/"), 20);
  r := 0; err := ok; x := 0;
  IF (op = "/") & (b = 0) THEN
    err := errDivZero
  ELSE
    CASE op OF
      "+": x := LONG(a) + b
    | "-": x := LONG(a) - b
    | "*": x := LONG(a) * b
    | "/": x := LONG(a) DIV b
    ELSE ASSERT(FALSE, 120)
    END;
    IF IntMath.FitsInt(x) THEN r := SHORT(x) ELSE err := errRange END
  END;
  ASSERT((err = ok) OR (r = 0), 60)
END Compute;

(*@ purpose: Применить операцию op к двум верхним элементам стека s.
    pre 20: s # NIL
    post -: err = ok => два верхних элемента заменены результатом операции
    modifies: s^, err
*)
PROCEDURE ApplyOp(op: CHAR; s: IntStack.Stack; VAR err: INTEGER);
  VAR a, b, r: INTEGER;
BEGIN
  ASSERT(s # NIL, 20);
  err := ok;
  IF (op # "+") & (op # "-") & (op # "*") & (op # "/") THEN
    err := errSyntax
  ELSIF IntStack.Size(s) < 2 THEN
    err := errUnderflow
  ELSE
    IntStack.Pop(s, b);
    IntStack.Pop(s, a);
    Compute(op, a, b, r, err);
    IF err = ok THEN IntStack.Push(s, r) END
  END
END ApplyOp;

(*@ purpose: Разобрать десятичное число с позиции i и положить его на стек s.
    pre 20: s # NIL
    pre 21: (i >= 0) & (i < LEN(expr))
    pre 22: (expr[i] >= "0") & (expr[i] <= "9")
    old oldI: i
    post 60: i > oldI
    post 61: i <= LEN(expr)
    post -: err = ok => на вершине s число из цифр expr[oldI..i)
    modifies: s^, i, err
*)
PROCEDURE PushNumber(expr: ARRAY OF CHAR; s: IntStack.Stack; VAR i, err: INTEGER);
  VAR oldI: INTEGER; num: LONGINT;
BEGIN
  ASSERT(s # NIL, 20);
  ASSERT((i >= 0) & (i < LEN(expr)), 21);
  ASSERT((expr[i] >= "0") & (expr[i] <= "9"), 22);
  oldI := i;
  num := 0; err := ok;
  (*@ invariant -: num = число из цифр expr[oldI..i) либо num > MAX(INTEGER)
      variant: LEN(expr) - i
  *)
  WHILE (i < LEN(expr)) & (expr[i] >= "0") & (expr[i] <= "9") DO
    IF num <= MAX(INTEGER) THEN
      num := num * 10 + (ORD(expr[i]) - ORD("0"))
    END;
    INC(i)
  END;
  IF num > MAX(INTEGER) THEN
    err := errRange
  ELSIF IntStack.IsFull(s) THEN
    err := errOverflow
  ELSE
    IntStack.Push(s, SHORT(num))
  END;
  ASSERT(i > oldI, 60);
  ASSERT(i <= LEN(expr), 61)
END PushNumber;

(*@ purpose: Вычислить выражение expr в обратной польской записи.
      Лексемы: десятичные числа без знака и операции + - * /,
      разделитель -- пробел. Деление -- DIV (округление к минус бесконечности).
    post 60: (err >= ok) & (err <= errRange)
    post 61: (err = ok) OR (value = 0)
    post -: err = ok => value = значение выражения expr
    modifies: value, err
    example: Eval("3 4 +") => value = 7, err = ok
    example: Eval("2 3 4 * +") => value = 14, err = ok
    example: Eval("1 +") => err = errUnderflow
    example: Eval("1 0 /") => err = errDivZero
    example: Eval("") => err = errSyntax
*)
PROCEDURE Eval*(expr: ARRAY OF CHAR; VAR value, err: INTEGER);
  VAR s: IntStack.Stack; i: INTEGER; c: CHAR;
BEGIN
  s := IntStack.New();
  i := 0; value := 0; err := ok;
  (*@ invariant -: s хранит результаты вычисления лексем из expr[0..i)
      variant: LEN(expr) - i
  *)
  WHILE (err = ok) & (i < LEN(expr)) & (expr[i] # 0X) DO
    c := expr[i];
    IF c = " " THEN
      INC(i)
    ELSIF (c >= "0") & (c <= "9") THEN
      PushNumber(expr, s, i, err)
    ELSE
      ApplyOp(c, s, err);
      INC(i)
    END
  END;
  IF err = ok THEN
    IF IntStack.Size(s) = 1 THEN IntStack.Pop(s, value) ELSE err := errSyntax END
  END;
  ASSERT((err >= ok) & (err <= errRange), 60);
  ASSERT((err = ok) OR (value = 0), 61)
END Eval;

END Rpn.
