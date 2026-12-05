(*@ module: LintContract
    kind: lib
    purpose: Проверка правил контракта процедур по дереву модуля: P-1, P-8, P-10, P-12, P-15, C-1.
    note: Правила, проверяемые здесь. P-1: перед каждой процедурой стоит аннотация. P-8: у каждой
      клаузы pre и post с кодом есть ровно один assert верхнего уровня тела с тем же кодом и
      тем же выражением; выражения сравниваются по дереву, а не по тексту. P-10: assert с кодами
      20..109 не стоят во вложенных операторах. P-12: коды pre идут подряд с 20, post -- с 60.
      P-15: вне модулей вида test код assert лежит в диапазоне 20..127. C-1: перед каждым while
      и repeat стоит аннотация с клаузами invariant и variant. Каждое нарушение -- одна ошибка
      в списке диагностик, текст начинается с номера правила и двоеточия.
*)
module LintContract;

import Annot, Ast, AstShow, Diag, ParseExpr, PState, Scan;

const
  Buf* = Scan.MaxLexeme;   (* размер буфера текста аннотации *)
  RenderBuf = 2 * Buf;     (* размер буфера представления выражения *)

(*@ purpose: Проверить, что узел n -- вызов процедуры assert без квалификатора.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    modifies: -
    example: узел для текста "assert(x, 20)" даёт true
*)
procedure IsAssert*(t: Ast.Tree; n: integer): boolean;
  var result: boolean; c: integer; name: array 16 of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  result := false;
  if Ast.Kind(t, n) = Ast.NCallStmt then
    c := Ast.Child(t, n, 0);
    if (c # Ast.NoNode) & (Ast.Kind(t, c) = Ast.NIdent) & (Ast.Child(t, c, 0) = Ast.NoNode)
        & (Ast.StringLength(t, Ast.Str(t, c)) < len(name)) then
      Ast.GetString(t, Ast.Str(t, c), name);
      result := name = "assert"
    end
  end;
  return result
end IsAssert;

(*@ purpose: Код вызова assert: значение второго аргумента-числа или -1, если его нет.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    post 60: result >= -1
    modifies: -
    example: для "assert(x, 20)" результат 20
*)
procedure AssertCode*(t: Ast.Tree; n: integer): integer;
  var result, a, b: integer;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  result := -1;
  a := Ast.Child(t, n, 1);
  if a # Ast.NoNode then
    b := Ast.Next(t, a);
    if (b # Ast.NoNode) & (Ast.Kind(t, b) = Ast.NIntLit) & (Ast.Val(t, b) <= 999999) then
      result := short(Ast.Val(t, b))
    end
  end;
  assert(result >= -1, 60);
  return result
end AssertCode;

(*@ purpose: Разобрать текст выражения клаузы в новое дерево; false, если не разобрался до
      конца текста.
    pre 20: text # ""
    post 60: ~result or (t2 # nil) & Ast.IsNode(t2, e)
    modifies: t2, e
    example: для "p # nil" ok = true и e -- узел сравнения
*)
procedure ParseClause*(text: array of char; var t2: Ast.Tree; var e: integer): boolean;
  var result: boolean; d2: Diag.List; p: PState.Parser;
begin
  assert(text # "", 20);
  t2 := Ast.New();
  d2 := Diag.New();
  p := PState.New(text, t2, d2);
  e := ParseExpr.Expr(p);
  result := ~PState.Failed(p) & (PState.Kind(p) = Scan.Eof) & (Diag.Errors(d2) = 0);
  if ~result then e := Ast.NoNode end;
  assert(~result or (t2 # nil) & Ast.IsNode(t2, e), 60);
  return result
end ParseClause;

(*@ purpose: Проверить, что выражение a дерева t и выражение b дерева t2 имеют одинаковое
      представление AstShow; представление, не уместившееся в буфер, считается различным.
    pre 20: (t # nil) & (t2 # nil)
    pre 21: Ast.IsNode(t, a) & Ast.IsNode(t2, b)
    modifies: -
    example: "p # nil" в аннотации и в assert совпадают независимо от переносов строк
*)
procedure SameExpr*(t: Ast.Tree; a: integer; t2: Ast.Tree; b: integer): boolean;
  var result: boolean; x, y: array RenderBuf of char;
begin
  assert((t # nil) & (t2 # nil), 20);
  assert(Ast.IsNode(t, a) & Ast.IsNode(t2, b), 21);
  x[len(x) - 2] := 0X;
  AstShow.Render(t, a, x);
  AstShow.Render(t2, b, y);
  result := (x = y) & (x[len(x) - 2] = 0X);
  return result
end SameExpr;

(*@ purpose: Найти среди операторов списка first (только верхний уровень) вызовы assert с
      кодом code; вернуть первый и число найденных.
    pre 20: t # nil
    pre 21: (first = Ast.NoNode) or Ast.IsNode(t, first)
    post 60: (count = 0) = (result = Ast.NoNode)
    modifies: count
    example: в теле с двумя assert(x, 20) count = 2
*)
procedure FindAssert(t: Ast.Tree; first, code: integer; var count: integer): integer;
  var result, n: integer;
begin
  assert(t # nil, 20);
  assert((first = Ast.NoNode) or Ast.IsNode(t, first), 21);
  result := Ast.NoNode; count := 0; n := first;
  (*@ invariant -: result -- первый найденный, count -- число найденных среди узлов до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    if IsAssert(t, n) & (AssertCode(t, n) = code) then
      if result = Ast.NoNode then result := n end;
      inc(count)
    end;
    n := Ast.Next(t, n)
  end;
  assert((count = 0) = (result = Ast.NoNode), 60);
  return result
end FindAssert;

(*@ purpose: Проверить клаузу i аннотации a с кодом из диапазона pre или post: ровно один
      assert верхнего уровня тела body с тем же кодом и выражением (P-8).
    pre 20: (t # nil) & (a # nil) & (d # nil)
    pre 21: (i >= 0) & (i < Annot.Count(a))
    pre 22: (body = Ast.NoNode) or Ast.IsNode(t, body)
    modifies: d^
    example: клауза "pre 20: p # nil" без assert с кодом 20 даёт ошибку P-8
*)
procedure CheckClause(t: Ast.Tree; body: integer; a: Annot.Annotation; i: integer;
    d: Diag.List);
  var found, count, e, e2: integer; t2: Ast.Tree; text: array Buf of char;
begin
  assert((t # nil) & (a # nil) & (d # nil), 20);
  assert((i >= 0) & (i < Annot.Count(a)), 21);
  assert((body = Ast.NoNode) or Ast.IsNode(t, body), 22);
  found := FindAssert(t, body, Annot.Code(a, i), count);
  if count = 0 then
    Diag.Add(d, Diag.Error, Annot.Line(a, i), Annot.Col(a, i),
      "P-8: clause has no assert with its code")
  elsif count > 1 then
    Diag.Add(d, Diag.Error, Ast.Line(t, found), Ast.Col(t, found),
      "P-8: several asserts with one code")
  elsif Annot.TextLength(a, i) = 0 then
    Diag.Add(d, Diag.Error, Annot.Line(a, i), Annot.Col(a, i),
      "P-8: clause has no expression")
  else
    Annot.GetText(a, i, text);
    e2 := Ast.Child(t, found, 1);
    if ~ParseClause(text, t2, e) then
      Diag.Add(d, Diag.Error, Annot.Line(a, i), Annot.Col(a, i),
        "P-8: clause expression does not parse")
    elsif ~SameExpr(t, e2, t2, e) then
      Diag.Add(d, Diag.Error, Ast.Line(t, found), Ast.Col(t, found),
        "P-8: assert differs from its clause")
    end
  end
end CheckClause;

(*@ purpose: Проверить наличие клаузы для assert n верхнего уровня тела: код 20..59 --
      клауза pre, 60..99 -- post (P-8); код вне таблицы вне модуля test -- ошибка P-15.
    pre 20: (t # nil) & (a # nil) & (d # nil)
    pre 21: Ast.IsNode(t, n) & IsAssert(t, n)
    modifies: d^
    example: assert(x, 25) без клаузы pre 25 даёт ошибку P-8
*)
procedure CheckTopAssert(t: Ast.Tree; n: integer; a: Annot.Annotation; isTest: boolean;
    d: Diag.List);
  var code, i, kind: integer; found: boolean;
begin
  assert((t # nil) & (a # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, n) & IsAssert(t, n), 21);
  code := AssertCode(t, n);
  if (code >= 20) & (code <= 99) then
    if code < 60 then kind := Annot.KPre else kind := Annot.KPost end;
    found := false;
    i := Annot.Find(a, kind, 0);
    (*@ invariant -: found -- среди клауз вида kind до i есть клауза с кодом code
        variant: Annot.Count(a) - i
    *)
    while (i >= 0) & (i < Annot.Count(a)) do
      if Annot.Code(a, i) = code then found := true end;
      i := Annot.Find(a, kind, i + 1)
    end;
    if ~found then
      Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
        "P-8: assert has no clause with its code")
    end
  elsif ~isTest & ((code < 20) or (code > 127)) then
    Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
      "P-15: assert code is out of the table")
  end
end CheckTopAssert;

(*@ purpose: Разобрать текст узла-аннотации ann.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, ann) & (Ast.Kind(t, ann) = Ast.NAnnot)
    post 60: result # nil
    modifies: d^
    example: для аннотации с одной клаузой purpose результат содержит одну клаузу
*)
procedure ParseAnnot*(t: Ast.Tree; ann: integer; d: Diag.List): Annot.Annotation;
  var result: Annot.Annotation; text: array Buf of char;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, ann) & (Ast.Kind(t, ann) = Ast.NAnnot), 21);
  Ast.GetString(t, Ast.Str(t, ann), text);
  result := Annot.Parse(text, Ast.Line(t, ann), Ast.Col(t, ann) + 3, d);
  assert(result # nil, 60);
  return result
end ParseAnnot;

(*@ purpose: Проверить клаузы-коды аннотации a: P-8 для каждой pre и post с кодом, P-12 для
      порядка кодов (pre с 20, post с 60, подряд).
    pre 20: (t # nil) & (a # nil) & (d # nil)
    pre 21: (body = Ast.NoNode) or Ast.IsNode(t, body)
    modifies: d^
    example: клаузы pre 20 и pre 22 дают ошибку P-12
*)
procedure CheckClauses(t: Ast.Tree; body: integer; a: Annot.Annotation; d: Diag.List);
  var i, k, pre, post: integer;
begin
  assert((t # nil) & (a # nil) & (d # nil), 20);
  assert((body = Ast.NoNode) or Ast.IsNode(t, body), 21);
  pre := 20; post := 60;
  for i := 0 to Annot.Count(a) - 1 do
    k := Annot.Kind(a, i);
    if ((k = Annot.KPre) or (k = Annot.KPost)) & (Annot.Code(a, i) >= 0) then
      CheckClause(t, body, a, i, d);
      if ((k = Annot.KPre) & (Annot.Code(a, i) # pre))
          or ((k = Annot.KPost) & (Annot.Code(a, i) # post)) then
        Diag.Add(d, Diag.Error, Annot.Line(a, i), Annot.Col(a, i),
          "P-12: codes are not consecutive")
      end;
      if k = Annot.KPre then inc(pre) else inc(post) end
    end
  end
end CheckClauses;

(*@ purpose: Проверить аннотацию перед циклом: клаузы invariant и variant (C-1).
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, stmt)
    pre 22: (prev = Ast.NoNode) or Ast.IsNode(t, prev)
    modifies: d^
    example: while без аннотации даёт ошибку C-1
*)
procedure CheckLoop(t: Ast.Tree; prev, stmt: integer; d: Diag.List);
  var a: Annot.Annotation;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, stmt), 21);
  assert((prev = Ast.NoNode) or Ast.IsNode(t, prev), 22);
  if (prev = Ast.NoNode) or (Ast.Kind(t, prev) # Ast.NAnnot) then
    Diag.Add(d, Diag.Error, Ast.Line(t, stmt), Ast.Col(t, stmt), "C-1: loop has no annotation")
  else
    a := ParseAnnot(t, prev, d);
    if (Annot.Find(a, Annot.KInvariant, 0) < 0) or (Annot.Find(a, Annot.KVariant, 0) < 0) then
      Diag.Add(d, Diag.Error, Ast.Line(t, stmt), Ast.Col(t, stmt),
        "C-1: loop annotation needs invariant and variant")
    end
  end
end CheckLoop;

(*@ purpose: Обойти список first вложенных операторов: P-10 и P-15 для assert, C-1 для
      циклов; спуск в дочерние списки каждого узла (узлы списка имеют номера меньше bound).
    pre 20: (t # nil) & (d # nil)
    pre 21: (first = Ast.NoNode) or Ast.IsNode(t, first)
    variant: bound
    modifies: d^
    example: assert(x, 30) внутри if даёт ошибку P-10
*)
procedure Nested(t: Ast.Tree; first, bound: integer; top, isTest: boolean; d: Diag.List);
  var n, prev, k, code, slot: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert((first = Ast.NoNode) or Ast.IsNode(t, first), 21);
  prev := Ast.NoNode; n := first;
  (*@ invariant -: проверены узлы списка до n и их потомки
      variant: Ast.Count(t) - n
  *)
  while (n # Ast.NoNode) & (n < bound) do
    k := Ast.Kind(t, n);
    if IsAssert(t, n) then
      code := AssertCode(t, n);
      if top then
        (* assert верхнего уровня проверен в CheckTopAssert *)
      elsif (code >= 20) & (code <= 109) then
        Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
          "P-10: contract assert in a nested statement")
      elsif ~isTest & ((code < 20) or (code > 127)) then
        Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
          "P-15: assert code is out of the table")
      end
    end;
    if (k = Ast.NWhile) or (k = Ast.NRepeat) then CheckLoop(t, prev, n, d) end;
    for slot := 0 to Ast.Children - 1 do
      Nested(t, Ast.Child(t, n, slot), n, false, isTest, d)
    end;
    prev := n; n := Ast.Next(t, n)
  end
end Nested;

(*@ purpose: P-15 для assert верхнего уровня списка first, не сверяемых с контрактом: код из
      таблицы 20..127 (в тестовом модуле -- любой).
    pre 20: (t # nil) & (d # nil)
    pre 21: (first = Ast.NoNode) or Ast.IsNode(t, first)
    modifies: d^
    example: assert(x > 0, 5) в теле модуля даёт ошибку P-15
*)
procedure TopCodes(t: Ast.Tree; first: integer; isTest: boolean; d: Diag.List);
  var n: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert((first = Ast.NoNode) or Ast.IsNode(t, first), 21);
  n := first;
  (*@ invariant -: проверены коды assert верхнего уровня среди узлов до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    if IsAssert(t, n) & ~isTest & ((AssertCode(t, n) < 20) or (AssertCode(t, n) > 127)) then
      Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
        "P-15: assert code is out of the table")
    end;
    n := Ast.Next(t, n)
  end
end TopCodes;

(*@ purpose: Проверить процедуру proc с аннотацией ann (может быть пустой): P-1, P-8, P-10,
      P-12, P-15, C-1.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, proc)
    pre 22: (ann = Ast.NoNode) or Ast.IsNode(t, ann) & (Ast.Kind(t, ann) = Ast.NAnnot)
    modifies: d^
    example: процедура без аннотации даёт ошибку P-1
*)
procedure CheckProc(t: Ast.Tree; ann, proc: integer; isTest: boolean; d: Diag.List);
  var a: Annot.Annotation; body, n: integer;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, proc), 21);
  assert((ann = Ast.NoNode) or Ast.IsNode(t, ann) & (Ast.Kind(t, ann) = Ast.NAnnot), 22);
  body := Ast.Child(t, proc, 3);
  if ann = Ast.NoNode then
    Diag.Add(d, Diag.Error, Ast.Line(t, proc), Ast.Col(t, proc),
      "P-1: procedure has no annotation");
    TopCodes(t, body, isTest, d)
  elsif Ast.Kind(t, proc) = Ast.NProcDecl then
    a := ParseAnnot(t, ann, d);
    CheckClauses(t, body, a, d);
    n := body;
    (*@ invariant -: проверены assert верхнего уровня среди узлов до n
        variant: Ast.Count(t) - n
    *)
    while n # Ast.NoNode do
      if IsAssert(t, n) then CheckTopAssert(t, n, a, isTest, d) end;
      n := Ast.Next(t, n)
    end
  end;
  Nested(t, body, proc, true, isTest, d)
end CheckProc;

(*@ purpose: Проверить, что заголовочная аннотация модуля объявляет вид test; ошибки разбора
      заголовка здесь не сообщаются (их сообщает LintModule).
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: -
    example: для заголовка с "kind: test" результат true
*)
procedure IsTestModule(t: Ast.Tree; root: integer; d: Diag.List): boolean;
  var result: boolean; a: Annot.Annotation; h, i: integer; text: array Buf of char;
    quiet: Diag.List;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  result := false; quiet := Diag.New(); (* ошибки заголовка сообщает LintModule *)
  h := Ast.Child(t, root, 3);
  (*@ invariant -: result -- среди заголовочных аннотаций до h есть kind: test
      variant: Ast.Count(t) - h
  *)
  while h # Ast.NoNode do
    a := ParseAnnot(t, h, quiet);
    i := Annot.Find(a, Annot.KKind, 0);
    if i >= 0 then
      Annot.GetText(a, i, text);
      if text = "test" then result := true end
    end;
    h := Ast.Next(t, h)
  end;
  return result
end IsTestModule;

(*@ purpose: Найти аннотацию опережающего описания процедуры proc (то же имя) среди описаний
      списка first, предшествующих proc; NoNode, если такого описания нет.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    pre 22: (first = Ast.NoNode) or Ast.IsNode(t, first)
    post 60: (result = Ast.NoNode) or Ast.IsNode(t, result) & (Ast.Kind(t, result) = Ast.NAnnot)
    modifies: -
    example: procedure ^ P с аннотацией и затем procedure P: результат -- аннотация первого
*)
procedure ForwardAnn*(t: Ast.Tree; first, proc: integer): integer;
  var result, n, prev: integer; x, y: array 256 of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  assert((first = Ast.NoNode) or Ast.IsNode(t, first), 22);
  result := Ast.NoNode; prev := Ast.NoNode; n := first;
  (*@ invariant -: result -- аннотация найденного опережающего описания среди узлов до n
      variant: Ast.Count(t) - n
  *)
  while (n # Ast.NoNode) & (n < proc) do
    if (Ast.Kind(t, n) = Ast.NForward) & (prev # Ast.NoNode) & (Ast.Kind(t, prev) = Ast.NAnnot)
        & (Ast.StringLength(t, Ast.Str(t, n)) < len(x))
        & (Ast.StringLength(t, Ast.Str(t, proc)) < len(y)) then
      Ast.GetString(t, Ast.Str(t, n), x);
      Ast.GetString(t, Ast.Str(t, proc), y);
      if x = y then result := prev end
    end;
    prev := n; n := Ast.Next(t, n)
  end;
  assert((result = Ast.NoNode) or Ast.IsNode(t, result) & (Ast.Kind(t, result) = Ast.NAnnot), 60);
  return result
end ForwardAnn;

(*@ purpose: Проверить правила контракта процедур и циклов модуля с корнем root, включая
      циклы и assert в теле модуля.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: модуль, где перед процедурой нет аннотации, даёт ошибку P-1
*)
procedure Check*(t: Ast.Tree; root: integer; d: Diag.List);
  var n, prev, ann, decls: integer; isTest: boolean;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  isTest := IsTestModule(t, root, d);
  decls := Ast.Child(t, root, 1);
  prev := Ast.NoNode; n := decls;
  (*@ invariant -: проверены процедуры среди узлов списка до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    if (Ast.Kind(t, n) = Ast.NProcDecl) or (Ast.Kind(t, n) = Ast.NForward) then
      ann := Ast.NoNode;
      if (prev # Ast.NoNode) & (Ast.Kind(t, prev) = Ast.NAnnot) then ann := prev
      elsif Ast.Kind(t, n) = Ast.NProcDecl then ann := ForwardAnn(t, decls, n)
      end;
      CheckProc(t, ann, n, isTest, d)
    end;
    prev := n; n := Ast.Next(t, n)
  end;
  TopCodes(t, Ast.Child(t, root, 2), isTest, d); (* тело модуля: assert(Valid(), 100) допустим *)
  Nested(t, Ast.Child(t, root, 2), root, true, isTest, d)
end Check;

end LintContract.
