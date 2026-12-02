(*@ module: ParseExpr
    kind: lib
    purpose: Разбор выражений и обозначений Оберона-К в узлы дерева.
    note: Разбор останавливается на первой ошибке (PState.Failed). Скобки вокруг выражения
      узла не создают. Обозначение M.x всегда разбирается как выбор поля NSelect над NIdent;
      квалификатор модуля в NIdent бывает только у Qualident. Вызов -- NCall; приведение
      типа и охрана типа не входят в подмножество, скобка после обозначения -- всегда вызов.
      Приоритеты: отношения ниже сложения, сложение ниже умножения, знак числа относится к
      первому слагаемому. Процедуры цикла рекурсии объединены вариантом
      PState.Remaining(p): перед каждым повторным входом в одну и ту же процедуру
      потребляется хотя бы одна лексема.
*)
module ParseExpr;

import Ast, PState, Scan;

(*@ purpose: Создать узел NIdent из текущей лексемы-идентификатора и принять её.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.Ident)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста " x": результат -- NIdent со строкой x
*)
procedure Ident1(p: PState.Parser): integer;
  var result, oldPos, line, col, str: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.Ident), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  str := PState.LexemeStr(p);
  result := PState.Mk(p, Ast.NIdent, line, col);
  if result # Ast.NoNode then Ast.SetStr(PState.Tree(p), result, str) end;
  PState.Next(p);
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end Ident1;

(*@ purpose: Разобрать имя после точки и соединить его с узлом first квалификатора.
    pre 20: p # nil
    pre 21: PState.Failed(p) or Ast.IsNode(PState.Tree(p), first)
    post 60: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста "T" и first -- NIdent M: результат -- NIdent T с c0 = M
*)
procedure Qualified(p: PState.Parser; first: integer): integer;
  var result, second: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), first), 21);
  result := first;
  if PState.Kind(p) # Scan.Ident then PState.Fail(p, "identifier expected")
  else
    second := Ident1(p);
    if second # Ast.NoNode then
      Ast.SetChild(PState.Tree(p), second, 0, first);
      result := second
    end
  end;
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 60);
  return result
end Qualified;

(*@ purpose: Разобрать имя, возможно с квалификатором M.name; результат -- NIdent (у
      квалифицированного c0 -- NIdent модуля).
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста "M.T": результат -- NIdent T с c0 = NIdent M
*)
procedure Qualident*(p: PState.Parser): integer;
  var result, oldPos: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  result := Ast.NoNode;
  if PState.Kind(p) # Scan.Ident then PState.Fail(p, "identifier expected")
  else
    result := Ident1(p);
    if ~PState.Failed(p) & (PState.Kind(p) = Scan.Dot) then
      PState.Next(p);
      result := Qualified(p, result)
    end
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end Qualident;

(*@ purpose: Разобрать имя поля после точки; результат -- узел NSelect с именем поля.
    pre 20: p # nil
    post 60: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста "b" и позиции точки line, col: узел NSelect со строкой b
*)
procedure Field(p: PState.Parser; line, col: integer): integer;
  var result, str: integer;
begin
  assert(p # nil, 20);
  result := Ast.NoNode;
  if PState.Kind(p) # Scan.Ident then PState.Fail(p, "field name expected")
  else
    str := PState.LexemeStr(p);
    result := PState.Mk(p, Ast.NSelect, line, col);
    if result # Ast.NoNode then Ast.SetStr(PState.Tree(p), result, str) end;
    PState.Next(p)
  end;
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 60);
  return result
end Field;

(*@ purpose: Создать узел NBinary с операцией op и операндами left и right.
    pre 20: p # nil
    pre 21: (line >= 1) & (col >= 1)
    pre 22: PState.Failed(p) or Ast.IsNode(PState.Tree(p), left)
      & Ast.IsNode(PState.Tree(p), right)
    post 60: (result = Ast.NoNode) = PState.Failed(p)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NBinary)
      & (Ast.Val(PState.Tree(p), result) = op)
      & (Ast.Child(PState.Tree(p), result, 0) = left)
      & (Ast.Child(PState.Tree(p), result, 1) = right)
    modifies: p^, PState.Tree(p)^
*)
procedure Bin(p: PState.Parser; op, line, col, left, right: integer): integer;
  var result: integer;
begin
  assert(p # nil, 20);
  assert((line >= 1) & (col >= 1), 21);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), left)
    & Ast.IsNode(PState.Tree(p), right), 22);
  result := PState.Mk(p, Ast.NBinary, line, col);
  if result # Ast.NoNode then
    Ast.SetVal(PState.Tree(p), result, op);
    Ast.SetChild(PState.Tree(p), result, 0, left);
    Ast.SetChild(PState.Tree(p), result, 1, right)
  end;
  assert((result = Ast.NoNode) = PState.Failed(p), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NBinary)
    & (Ast.Val(PState.Tree(p), result) = op)
    & (Ast.Child(PState.Tree(p), result, 0) = left)
    & (Ast.Child(PState.Tree(p), result, 1) = right), 61);
  return result
end Bin;

(*@ purpose: Создать узел NUnary с операцией op и операндом operand.
    pre 20: p # nil
    pre 21: (line >= 1) & (col >= 1)
    pre 22: PState.Failed(p) or Ast.IsNode(PState.Tree(p), operand)
    post 60: (result = Ast.NoNode) = PState.Failed(p)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NUnary)
      & (Ast.Val(PState.Tree(p), result) = op)
      & (Ast.Child(PState.Tree(p), result, 0) = operand)
    modifies: p^, PState.Tree(p)^
*)
procedure Un(p: PState.Parser; op, line, col, operand: integer): integer;
  var result: integer;
begin
  assert(p # nil, 20);
  assert((line >= 1) & (col >= 1), 21);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), operand), 22);
  result := PState.Mk(p, Ast.NUnary, line, col);
  if result # Ast.NoNode then
    Ast.SetVal(PState.Tree(p), result, op);
    Ast.SetChild(PState.Tree(p), result, 0, operand)
  end;
  assert((result = Ast.NoNode) = PState.Failed(p), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NUnary)
    & (Ast.Val(PState.Tree(p), result) = op)
    & (Ast.Child(PState.Tree(p), result, 0) = operand), 61);
  return result
end Un;

(*@ purpose: Разобрать литерал: число, знак, строку или nil.
    pre 20: p # nil
    pre 21: (PState.Kind(p) = Scan.Int) or (PState.Kind(p) = Scan.Char) or (PState.Kind(p) =
      Scan.Real)
    or (PState.Kind(p) = Scan.String) or (PState.Kind(p) = Scan.KwNil)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    modifies: p^, PState.Tree(p)^
    example: для текста " 42": результат -- NIntLit со значением 42
*)
procedure Literal(p: PState.Parser): integer;
  var result, oldPos, k, nk, line, col, str: integer; val: longint;
begin
  assert(p # nil, 20);
  assert((PState.Kind(p) = Scan.Int) or (PState.Kind(p) = Scan.Char) or (PState.Kind(p) = Scan.Real)
    or (PState.Kind(p) = Scan.String) or (PState.Kind(p) = Scan.KwNil), 21);
  oldPos := PState.Position(p);
  k := PState.Kind(p); line := PState.Line(p); col := PState.Col(p);
  val := 0; str := Ast.NoStr; nk := Ast.NNil;
  if k = Scan.Int then nk := Ast.NIntLit; val := PState.IntValue(p)
  elsif k = Scan.Char then nk := Ast.NCharLit; val := PState.IntValue(p)
  elsif k = Scan.Real then nk := Ast.NRealLit; str := PState.LexemeStr(p)
  elsif k = Scan.String then nk := Ast.NStringLit; str := PState.LexemeStr(p)
  end;
  result := PState.Mk(p, nk, line, col);
  if result # Ast.NoNode then
    Ast.SetVal(PState.Tree(p), result, val);
    Ast.SetStr(PState.Tree(p), result, str)
  end;
  PState.Next(p);
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end Literal;

(*@ purpose: Разобрать выражение: простое выражение с необязательным отношением.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "a + b * c" умножение вложено в сложение
*)
procedure ^ Expr*(p: PState.Parser): integer;

(*@ purpose: Разобрать список выражений через запятую; результат -- первый узел списка (связаны
      через next).
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "a, b": два узла, связанные через next
*)
procedure ExprList*(p: PState.Parser): integer;
  var result, oldPos, first, last: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  first := Ast.NoNode; last := Ast.NoNode;
  (*@ invariant -: first и last -- начало и конец списка уже разобранных выражений
      variant: PState.Remaining(p)
  *)
  repeat
    PState.Link(p, first, last, Expr(p))
  until ~PState.Accept(p, Scan.Comma);
  result := first;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end ExprList;

(*@ purpose: Разобрать обозначение: имя с выбором поля, индексами и разыменованием; скобка вызова не
      принимается.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "a.b[i]^": результат -- разыменование индекса выбора
*)
procedure Designator*(p: PState.Parser): integer;
  var result, oldPos, k, line, col, n, list: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  result := Ast.NoNode;
  if PState.Kind(p) # Scan.Ident then PState.Fail(p, "identifier expected")
  else result := Ident1(p)
  end;
  k := PState.Kind(p);
  (*@ invariant -: result -- обозначение, разобранное к этому моменту
      variant: PState.Remaining(p)
  *)
  while (k = Scan.Dot) or (k = Scan.LBrack) or (k = Scan.Caret) do
    line := PState.Line(p); col := PState.Col(p);
    PState.Next(p);
    n := Ast.NoNode;
    if k = Scan.Dot then n := Field(p, line, col)
    elsif k = Scan.LBrack then
      list := ExprList(p);
      PState.Expect(p, Scan.RBrack, "] expected");
      n := PState.Mk(p, Ast.NIndex, line, col);
      if n # Ast.NoNode then Ast.SetChild(PState.Tree(p), n, 1, list) end
    else
      n := PState.Mk(p, Ast.NDeref, line, col)
    end;
    if n # Ast.NoNode then Ast.SetChild(PState.Tree(p), n, 0, result) end;
    result := n;
    k := PState.Kind(p)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end Designator;

(*@ purpose: Разобрать множество в фигурных скобках с элементами и диапазонами.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.LBrace)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "{1, 3..5}": NSet из двух NElement
*)
procedure SetExpr(p: PState.Parser): integer;
  var result, oldPos, line, col, eline, ecol, lo, hi, el, first, last: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.LBrace), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  first := Ast.NoNode; last := Ast.NoNode;
  if PState.Kind(p) # Scan.RBrace then
    (*@ invariant -: first и last -- начало и конец списка разобранных элементов
        variant: PState.Remaining(p)
    *)
    repeat
      eline := PState.Line(p); ecol := PState.Col(p);
      lo := Expr(p);
      hi := Ast.NoNode;
      if PState.Accept(p, Scan.Upto) then hi := Expr(p) end;
      el := PState.Mk(p, Ast.NElement, eline, ecol);
      if el # Ast.NoNode then
        Ast.SetChild(PState.Tree(p), el, 0, lo);
        Ast.SetChild(PState.Tree(p), el, 1, hi)
      end;
      PState.Link(p, first, last, el)
    until ~PState.Accept(p, Scan.Comma)
  end;
  PState.Expect(p, Scan.RBrace, "} expected");
  result := PState.Mk(p, Ast.NSet, line, col);
  if result # Ast.NoNode then Ast.SetChild(PState.Tree(p), result, 0, first) end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end SetExpr;

(*@ purpose: Разобрать множитель: литерал, множество, выражение в скобках, отрицание или обозначение
      с вызовом.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "f(x)": результат -- NCall
*)
procedure Factor(p: PState.Parser): integer;
  var result, oldPos, k, line, col, n, args: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  k := PState.Kind(p); line := PState.Line(p); col := PState.Col(p);
  result := Ast.NoNode;
  if (k = Scan.Int) or (k = Scan.Char) or (k = Scan.Real) or (k = Scan.String)
      or (k = Scan.KwNil) then
    result := Literal(p)
  elsif k = Scan.LBrace then result := SetExpr(p)
  elsif k = Scan.LParen then
    PState.Next(p);
    result := Expr(p);
    PState.Expect(p, Scan.RParen, ") expected")
  elsif k = Scan.Tilde then
    PState.Next(p);
    n := Factor(p);
    result := Un(p, Scan.Tilde, line, col, n)
  elsif k = Scan.Ident then
    result := Designator(p);
    (*@ invariant -: result -- выражение, разобранное к этому моменту
        variant: PState.Remaining(p)
    *)
    while ~PState.Failed(p) & (PState.Kind(p) = Scan.LParen) do
      line := PState.Line(p); col := PState.Col(p);
      PState.Next(p);
      args := Ast.NoNode;
      if PState.Kind(p) # Scan.RParen then args := ExprList(p) end;
      PState.Expect(p, Scan.RParen, ") expected");
      n := PState.Mk(p, Ast.NCall, line, col);
      if n # Ast.NoNode then
        Ast.SetChild(PState.Tree(p), n, 0, result);
        Ast.SetChild(PState.Tree(p), n, 1, args);
        result := n
      end
    end
  else PState.Fail(p, "expression expected")
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end Factor;

(*@ purpose: Разобрать слагаемое: множители с операциями умножения, деления, div, mod и &,
      левоассоциативно.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "a * b / c": деление над умножением, левоассоциативно
*)
procedure Term(p: PState.Parser): integer;
  var result, oldPos, k, op, line, col, right: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  result := Factor(p);
  k := PState.Kind(p);
  (*@ invariant -: result -- разобранная часть слагаемого
      variant: PState.Remaining(p)
  *)
  while (k = Scan.Times) or (k = Scan.Slash) or (k = Scan.KwDiv) or (k = Scan.KwMod)
      or (k = Scan.And) do
    op := k; line := PState.Line(p); col := PState.Col(p);
    PState.Next(p);
    right := Factor(p);
    result := Bin(p, op, line, col, result, right);
    k := PState.Kind(p)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end Term;

(*@ purpose: Разобрать простое выражение: необязательный знак, слагаемые с операциями (+, -, or),
      левоассоциативно.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "-a + b": знак относится к a, затем сложение
*)
procedure SimpleExpr(p: PState.Parser): integer;
  var result, oldPos, k, op, line, col, right: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  k := PState.Kind(p); line := PState.Line(p); col := PState.Col(p);
  if (k = Scan.Plus) or (k = Scan.Minus) then
    PState.Next(p);
    right := Term(p);
    result := Un(p, k, line, col, right)
  else result := Term(p)
  end;
  k := PState.Kind(p);
  (*@ invariant -: result -- разобранная часть простого выражения
      variant: PState.Remaining(p)
  *)
  while (k = Scan.Plus) or (k = Scan.Minus) or (k = Scan.KwOr) do
    op := k; line := PState.Line(p); col := PState.Col(p);
    PState.Next(p);
    right := Term(p);
    result := Bin(p, op, line, col, result, right);
    k := PState.Kind(p)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end SimpleExpr;

procedure Expr*(p: PState.Parser): integer;
  var result, oldPos, k, line, col, right: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  result := SimpleExpr(p);
  k := PState.Kind(p); line := PState.Line(p); col := PState.Col(p);
  if (k = Scan.Eql) or (k = Scan.Neq) or (k = Scan.Lss) or (k = Scan.Leq)
      or (k = Scan.Gtr) or (k = Scan.Geq) or (k = Scan.KwIn) then
    PState.Next(p);
    right := SimpleExpr(p);
    result := Bin(p, k, line, col, result, right)
  elsif k = Scan.KwIs then PState.Fail(p, "is is not supported")
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end Expr;

end ParseExpr.
