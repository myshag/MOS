(*@ module: LintFrame
    kind: lib
    purpose: Проверка рамки тела процедуры по дереву: порядок частей, снимки old, return.
    note: Правила. P-8: верхний уровень тела идёт в порядке pre-assert (коды 20..59), снимки
      old, рабочая часть, post-assert (60..99), assert инварианта (100..109), return; коды
      внутри pre и внутри post растут. P-9: клаузе old имя: E соответствует локальная переменная
      имя и присваивание имя := E среди операторов верхнего уровня. P-11: функция заканчивается
      return; экспортированная функция или функция с клаузой post -- return result. L-3: return
      стоит только последним оператором функции. Нарушение -- одна ошибка с номером правила.
*)
module LintFrame;

import Annot, Ast, Diag, LintContract, LintNames;

const
  NameBuf = 64;
  Buf = 1024;                 (* размер буфера текста клаузы *)
  ClsPre = 0; ClsOld = 1; ClsWork = 2; ClsPost = 3; ClsInv = 4; ClsReturn = 5;

(*@ purpose: Добавить ошибку с текстом text на позицию узла n.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, n)
    modifies: d^
    example: Fail(t, n, d, "S-2: more than 6 parameters") добавляет ошибку на позицию n
*)
procedure Fail(t: Ast.Tree; n: integer; d: Diag.List; text: array of char);
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, n), 21);
  Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n), text)
end Fail;

(*@ purpose: Проверить, что узел n -- идентификатор без квалификатора с именем s.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    modifies: -
    example: для узла ident result и s = "result" результат true
*)
procedure IsIdent(t: Ast.Tree; n: integer; s: array of char): boolean;
  var result: boolean; name: array NameBuf of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  result := (Ast.Kind(t, n) = Ast.NIdent) & (Ast.Child(t, n, 0) = Ast.NoNode)
    & LintNames.Name(t, n, name) & (name = s);
  return result
end IsIdent;

(*@ purpose: Проверить, что узел n -- присваивание переменной, названной в клаузе old из a.
    pre 20: (t # nil) & (a # nil)
    pre 21: Ast.IsNode(t, n)
    modifies: -
    example: при клаузе old oldSize присваивание oldSize := 0 даёт true
*)
procedure IsSnapshot(t: Ast.Tree; n: integer; a: Annot.Annotation): boolean;
  var result: boolean; i: integer; name: array Annot.MaxName of char;
begin
  assert((t # nil) & (a # nil), 20);
  assert(Ast.IsNode(t, n), 21);
  result := false;
  if (Ast.Kind(t, n) = Ast.NAssign) & (Ast.Child(t, n, 0) # Ast.NoNode) then
    i := Annot.Find(a, Annot.KOld, 0);
    (*@ invariant -: result -- имя левой части равно имени одной из клауз old до i
        variant: Annot.Count(a) - i
    *)
    while (i >= 0) & (i < Annot.Count(a)) & ~result do
      Annot.GetName(a, i, name);
      result := IsIdent(t, Ast.Child(t, n, 0), name);
      i := Annot.Find(a, Annot.KOld, i + 1)
    end
  end;
  return result
end IsSnapshot;

(*@ purpose: Часть рамки, к которой относится оператор n верхнего уровня; -1 для аннотации.
    pre 20: (t # nil) & (a # nil)
    pre 21: Ast.IsNode(t, n)
    post 60: (result >= -1) & (result <= ClsReturn)
    modifies: -
    example: assert(x, 21) -- ClsPre, assert(x, 60) -- ClsPost
*)
procedure Part(t: Ast.Tree; n: integer; a: Annot.Annotation): integer;
  var result, code: integer;
begin
  assert((t # nil) & (a # nil), 20);
  assert(Ast.IsNode(t, n), 21);
  if Ast.Kind(t, n) = Ast.NAnnot then result := -1
  elsif Ast.Kind(t, n) = Ast.NReturn then result := ClsReturn
  elsif IsSnapshot(t, n, a) then result := ClsOld
  elsif LintContract.IsAssert(t, n) then
    code := LintContract.AssertCode(t, n);
    if (code >= 20) & (code <= 59) then result := ClsPre
    elsif (code >= 60) & (code <= 99) then result := ClsPost
    elsif (code >= 100) & (code <= 109) then result := ClsInv
    else result := ClsWork
    end
  else result := ClsWork
  end;
  assert((result >= -1) & (result <= ClsReturn), 60);
  return result
end Part;

(*@ purpose: Проверить, что код assert n выше последнего кода last той же части; обновить last.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, n)
    modifies: last, d^
    example: после assert(x, 20) следующий assert(y, 20) даёт ошибку P-8
*)
procedure CheckGrowth(t: Ast.Tree; n: integer; d: Diag.List; var last: integer);
  var code: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, n), 21);
  code := LintContract.AssertCode(t, n);
  if code <= last then Fail(t, n, d, "P-8: codes do not grow") end;
  last := code
end CheckGrowth;

(*@ purpose: Проверить порядок частей верхнего уровня тела body и рост кодов (P-8).
    pre 20: (t # nil) & (a # nil) & (d # nil)
    pre 21: (body = Ast.NoNode) or Ast.IsNode(t, body)
    modifies: d^
    example: assert(x, 60) перед рабочей частью даёт ошибку P-8
*)
procedure CheckOrder(t: Ast.Tree; body: integer; a: Annot.Annotation; d: Diag.List);
  var n, c, phase, lastPre, lastPost: integer;
begin
  assert((t # nil) & (a # nil) & (d # nil), 20);
  assert((body = Ast.NoNode) or Ast.IsNode(t, body), 21);
  phase := ClsPre; lastPre := 19; lastPost := 59; n := body;
  (*@ invariant -: phase -- наибольшая часть рамки среди операторов до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    c := Part(t, n, a);
    if c < 0 then
      (* аннотация: на рамку не влияет *)
    elsif (c < phase) or ((c = ClsWork) & (phase > ClsWork)) then
      Fail(t, n, d, "P-8: statement is out of frame order")
    else
      phase := c;
      if c = ClsPre then CheckGrowth(t, n, d, lastPre)
      elsif c = ClsPost then CheckGrowth(t, n, d, lastPost)
      end
    end;
    n := Ast.Next(t, n)
  end
end CheckOrder;

(*@ purpose: Проверить, что среди локальных описаний процедуры proc есть переменная с именем name.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    modifies: -
    example: для proc с var oldSize и name = "oldSize" результат true
*)
procedure HasLocalVar(t: Ast.Tree; proc: integer; name: array of char): boolean;
  var result: boolean; n: integer; s: array NameBuf of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  result := false;
  n := Ast.Child(t, proc, 2);
  (*@ invariant -: result -- переменная найдена среди локальных описаний до n
      variant: Ast.Count(t) - n
  *)
  while (n # Ast.NoNode) & ~result do
    result := (Ast.Kind(t, n) = Ast.NVarDecl) & LintNames.Name(t, n, s) & (s = name);
    n := Ast.Next(t, n)
  end;
  return result
end HasLocalVar;

(*@ purpose: Проверить, что среди операторов верхнего уровня списка body есть присваивание
      name := E, где E совпадает с выражением e2 дерева t2.
    pre 20: (t # nil) & (t2 # nil)
    pre 21: (body = Ast.NoNode) or Ast.IsNode(t, body)
    modifies: -
    example: для name = "oldSize", E = "Size(s)" и оператора oldSize := Size(s) результат true
*)
procedure HasSnapshot(t: Ast.Tree; body: integer; name: array of char; t2: Ast.Tree;
    e2: integer): boolean;
  var result: boolean; n: integer;
begin
  assert((t # nil) & (t2 # nil), 20);
  assert((body = Ast.NoNode) or Ast.IsNode(t, body), 21);
  result := false;
  n := body;
  (*@ invariant -: result -- снимок найден среди операторов до n
      variant: Ast.Count(t) - n
  *)
  while (n # Ast.NoNode) & ~result do
    if (Ast.Kind(t, n) = Ast.NAssign) & (Ast.Child(t, n, 0) # Ast.NoNode)
        & (Ast.Child(t, n, 1) # Ast.NoNode) & IsIdent(t, Ast.Child(t, n, 0), name) then
      result := LintContract.SameExpr(t, Ast.Child(t, n, 1), t2, e2)
    end;
    n := Ast.Next(t, n)
  end;
  return result
end HasSnapshot;

(*@ purpose: Проверить P-9 для каждой клаузы old аннотации a процедуры proc.
    pre 20: (t # nil) & (a # nil) & (d # nil)
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    modifies: d^
    example: old oldSize: Size(s) без присваивания oldSize := Size(s) даёт ошибку P-9
*)
procedure CheckOld(t: Ast.Tree; proc: integer; a: Annot.Annotation; d: Diag.List);
  var i, e: integer; t2: Ast.Tree; name: array Annot.MaxName of char; text: array Buf of char;
begin
  assert((t # nil) & (a # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  i := Annot.Find(a, Annot.KOld, 0);
  (*@ invariant -: проверены клаузы old до i
      variant: Annot.Count(a) - i
  *)
  while (i >= 0) & (i < Annot.Count(a)) do
    Annot.GetName(a, i, name);
    if ~HasLocalVar(t, proc, name) then
      Diag.Add(d, Diag.Error, Annot.Line(a, i), Annot.Col(a, i),
        "P-9: old name is not a local variable")
    end;
    if (Annot.TextLength(a, i) > 0) & (Annot.TextLength(a, i) < len(text)) then
      Annot.GetText(a, i, text);
      if ~LintContract.ParseClause(text, t2, e)
          or ~HasSnapshot(t, Ast.Child(t, proc, 3), name, t2, e) then
        Diag.Add(d, Diag.Error, Annot.Line(a, i), Annot.Col(a, i),
          "P-9: old clause has no snapshot assignment")
      end
    end;
    i := Annot.Find(a, Annot.KOld, i + 1)
  end
end CheckOld;

(*@ purpose: Последний оператор списка body, не считая аннотаций; NoNode для пустого списка.
    pre 20: t # nil
    pre 21: (body = Ast.NoNode) or Ast.IsNode(t, body)
    post 60: (result = Ast.NoNode) or Ast.IsNode(t, result)
    modifies: -
    example: для списка x := 1; y := 2 результат -- присваивание y
*)
procedure LastStmt(t: Ast.Tree; body: integer): integer;
  var result, n: integer;
begin
  assert(t # nil, 20);
  assert((body = Ast.NoNode) or Ast.IsNode(t, body), 21);
  result := Ast.NoNode; n := body;
  (*@ invariant -: result -- последний оператор среди узлов до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    if Ast.Kind(t, n) # Ast.NAnnot then result := n end;
    n := Ast.Next(t, n)
  end;
  assert((result = Ast.NoNode) or Ast.IsNode(t, result), 60);
  return result
end LastStmt;

(*@ purpose: Проверить P-11 для функции proc: конец тела и вид выражения return.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    modifies: d^
    example: экспортированная функция, заканчивающаяся return x, даёт ошибку P-11
*)
procedure CheckResult(t: Ast.Tree; proc: integer; a: Annot.Annotation; d: Diag.List);
  var last, e: integer; strict: boolean;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  last := LastStmt(t, Ast.Child(t, proc, 3));
  if (last = Ast.NoNode) or (Ast.Kind(t, last) # Ast.NReturn) then
    Fail(t, proc, d, "P-11: function does not end with return")
  else
    strict := Ast.Val(t, proc) = 1;
    if (a # nil) & (Annot.Find(a, Annot.KPost, 0) >= 0) then strict := true end;
    e := Ast.Child(t, last, 0);
    if strict & ((e = Ast.NoNode) or ~IsIdent(t, e, "result")) then
      Fail(t, last, d, "P-11: function must end with return result")
    end
  end
end CheckResult;

(*@ purpose: Проверить, что return n -- последний оператор какой-либо функции модуля root (L-3).
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n) & Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: -
    example: return внутри if -- false
*)
procedure IsFinalReturn(t: Ast.Tree; root, n: integer): boolean;
  var result: boolean; p: integer;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n) & Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  result := false;
  p := Ast.Child(t, root, 1);
  (*@ invariant -: result -- n последний оператор функции среди описаний до p
      variant: Ast.Count(t) - p
  *)
  while (p # Ast.NoNode) & ~result do
    if (Ast.Kind(t, p) = Ast.NProcDecl) & (Ast.Child(t, p, 1) # Ast.NoNode) then
      result := LastStmt(t, Ast.Child(t, p, 3)) = n
    end;
    p := Ast.Next(t, p)
  end;
  return result
end IsFinalReturn;

(*@ purpose: Проверить L-3: каждый return -- последний оператор функции.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: return внутри if даёт ошибку L-3
*)
procedure CheckReturns(t: Ast.Tree; root: integer; d: Diag.List);
  var n: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  n := 1;
  (*@ invariant -: проверены узлы с номерами меньше n
      variant: Ast.Count(t) - n
  *)
  while n < Ast.Count(t) do
    if (Ast.Kind(t, n) = Ast.NReturn) & ~IsFinalReturn(t, root, n) then
      Fail(t, n, d, "L-3: return is not the last statement of a function")
    end;
    inc(n)
  end
end CheckReturns;

(*@ purpose: Проверить рамку и return одной процедуры proc с аннотацией ann (или NoNode).
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    modifies: d^
    example: функция без return в конце даёт ошибку P-11
*)
procedure CheckProc(t: Ast.Tree; ann, proc: integer; d: Diag.List);
  var a: Annot.Annotation; scratch: Diag.List;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  a := nil;
  if ann # Ast.NoNode then
    scratch := Diag.New();
    a := LintContract.ParseAnnot(t, ann, scratch);
    CheckOrder(t, Ast.Child(t, proc, 3), a, d);
    CheckOld(t, proc, a, d)
  end;
  if Ast.Child(t, proc, 1) # Ast.NoNode then CheckResult(t, proc, a, d) end
end CheckProc;

(*@ purpose: Проверить рамку, снимки old и return всех процедур модуля с корнем root.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: old без присваивания-снимка даёт ошибку P-9
*)
procedure Check*(t: Ast.Tree; root: integer; d: Diag.List);
  var n, prev, ann, decls: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  decls := Ast.Child(t, root, 1);
  prev := Ast.NoNode; n := decls;
  (*@ invariant -: проверены процедуры среди описаний до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    if Ast.Kind(t, n) = Ast.NProcDecl then
      ann := Ast.NoNode;
      if (prev # Ast.NoNode) & (Ast.Kind(t, prev) = Ast.NAnnot) then ann := prev
      else ann := LintContract.ForwardAnn(t, decls, n)
      end;
      CheckProc(t, ann, n, d)
    end;
    prev := n; n := Ast.Next(t, n)
  end;
  CheckReturns(t, root, d)
end Check;

end LintFrame.
