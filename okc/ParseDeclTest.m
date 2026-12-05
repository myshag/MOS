(*@ module: ParseDeclTest
    kind: test
    purpose: Тесты контракта ParseDecl.
*)
module ParseDeclTest;

import Ast, AstShow, Diag, Out, ParseDecl, PState, Scan, Strings;

var
  bad: integer;
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  s: array 4096 of char;
  root, i: integer;

(*@ purpose: Начать разбор src с новыми деревом и диагностиками; знак ` -- перевод строки.
    modifies: state
*)
procedure Start(src: array of char);
  var j: integer;
begin
  for j := 0 to len(src) - 1 do
    if src[j] = "`" then src[j] := 0AX end
  end;
  t := Ast.New();
  d := Diag.New();
  p := PState.New(src, t, d)
end Start;

(*@ purpose: Проверить, что модуль src разобран до конца текста и даёт представление expected.
    modifies: state
*)
procedure Check(src, expected: array of char);
begin
  Start(src);
  root := ParseDecl.Module(p);
  assert(~PState.Failed(p));
  assert(PState.Kind(p) = Scan.Eof);
  assert(Diag.Errors(d) = 0);
  AstShow.Render(t, root, s);
  assert(s = expected)
end Check;

(*@ purpose: То же, что Check, для ожидаемого представления из двух частей.
    modifies: state
*)
procedure Check2(src, e1, e2: array of char);
  var e: array 1024 of char;
begin
  copy(e1, e);
  Strings.Append(e2, e);
  Check(src, e)
end Check2;

(*@ purpose: Проверить, что разбор модуля src остановлен ровно одной ошибкой.
    modifies: state
*)
procedure Fails(src: array of char);
begin
  Start(src);
  root := ParseDecl.Module(p);
  assert(PState.Failed(p));
  assert(Diag.Errors(d) = 1)
end Fails;

(*@ purpose: Проверить Fails и позицию ошибки (line, col).
    modifies: state
*)
procedure FailsAt(src: array of char; line, col: integer);
begin
  Fails(src);
  assert((Diag.Line(d, 0) = line) & (Diag.Col(d, 0) = col))
end FailsAt;

(*@ purpose: Записать в out представления узлов списка с n через " | ".
    modifies: out
*)
procedure Items(n: integer; var out: array of char);
  var item: array 1024 of char;
begin
  out[0] := 0X;
  (*@ invariant -: out -- представления узлов списка до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    AstShow.Render(t, n, item);
    if out[0] # 0X then Strings.Append(" | ", out) end;
    Strings.Append(item, out);
    n := Ast.Next(t, n)
  end
end Items;

(*@ purpose: Проверить, что разбор src остановлен ошибкой с текстом msg; несовпадение
      печатается и считается в bad.
    modifies: state
*)
procedure FailsWith(src, msg: array of char);
  var m: array Diag.MaxText of char;
begin
  Start(src);
  root := ParseDecl.Module(p);
  m[0] := 0X;
  if Diag.Errors(d) >= 1 then Diag.GetText(d, 0, m) end;
  if ~PState.Failed(p) or (Diag.Errors(d) # 1) or (m # msg) then
    Out.String("FailsWith: "); Out.String(src); Out.String(" -> "); Out.String(m); Out.Ln;
    inc(bad)
  end
end FailsWith;

begin
  (* пустой модуль и заголовок *)
  Check("module M; end M.", "(module M)");
  Check("module M;`end M.`", "(module M)");
  Check("(*@ module: M *) module M; end M.", '(module M (header (@ " module: M ")))');
  Start("module M; end M.");
  root := ParseDecl.Module(p);
  assert(Ast.Kind(t, root) = Ast.NModule);
  Ast.GetString(t, short(Ast.Val(t, root)), s); assert(s = "M");
  assert((Ast.Line(t, root) = 1) & (Ast.Col(t, root) = 1));

  (* импорт *)
  Check("module M; import Out; end M.", "(module M (imports (import Out)))");
  Check("module M; import Out, Strings; end M.",
    "(module M (imports (import Out) (import Strings)))");

  (* описания *)
  Check("module M; const N* = 10; K = N + 1; end M.",
    "(module M (decls (const N* 10) (const K (+ N 1))))");
  Check("module M; type T = record x: integer end; P* = pointer to T; end M.",
    "(module M (decls (type T (record (field x integer))) (type P* (pointer T))))");
  Check("module M; var a, b*: integer; s: array 8 of char; end M.",
    "(module M (decls (vdecl a integer) (vdecl b* integer) (vdecl s (array 8 char))))");
  Check("module M; const A = 1; var x: integer; const B = 2; end M.",
    "(module M (decls (const A 1) (vdecl x integer) (const B 2)))");
  Check("module M; const var type end M.", "(module M)");

  (* процедуры *)
  Check("module M; procedure P; end P; end M.", "(module M (decls (procdecl P)))");
  Check2("module M; procedure P*(x: integer): integer; var y: integer;`begin y := x end P; end M.",
    "(module M (decls (procdecl P* (param x integer) integer (locals (vdecl y integer)) ",
    "(body (:= y x)))))");
  Check("module M; procedure P(var a: integer; b: char); end P; end M.",
    "(module M (decls (procdecl P (var a integer) (param b char))))");
  Check("module M; procedure P; begin end P; end M.", "(module M (decls (procdecl P)))");
  Check("module M; begin x := 1 end M.", "(module M (body (:= x 1)))");
  Check("module M; var x: integer; begin x := 1 end M.",
    "(module M (decls (vdecl x integer)) (body (:= x 1)))");
  Check("module M; procedure ^ Q*(x: integer); procedure Q*(x: integer); begin end Q; end M.",
    "(module M (decls (forward Q* (param x integer)) (procdecl Q* (param x integer))))");
  Check("module M; procedure P; const C = 1; type T = integer; var v: T; begin end P; end M.",
    "(module M (decls (procdecl P (locals (const C 1) (type T integer) (vdecl v T)))))");

  (* аннотации *)
  Check("module M; (*@ a: b *) const N = 1; end M.", '(module M (decls (@ " a: b ") (const N 1)))');
  Check("module M; const N = 1; (*@ a: b *) end M.", '(module M (decls (const N 1) (@ " a: b ")))');
  Check("module M; (*@ a: b *) procedure P; end P; end M.",
    '(module M (decls (@ " a: b ") (procdecl P)))');
  Check("module M; procedure P; (*@ a: b *) begin end P; end M.",
    '(module M (decls (procdecl P (locals (@ " a: b ")))))');
  Check("module M; procedure P; begin (*@ a: b *) x := 1 end P; end M.",
    '(module M (decls (procdecl P (body (@ " a: b ") (:= x 1)))))');
  Check("module M; begin x := 1 (*@ a: b *) end M.",
    '(module M (body (:= x 1) (@ " a: b ")))');

  (* позиции *)
  Start("module M;`  const N* = 1;`  procedure P; end P;`end M.");
  root := ParseDecl.Module(p);
  i := Ast.Child(t, root, 1);
  assert((Ast.Kind(t, i) = Ast.NConstDecl) & (Ast.Line(t, i) = 2) & (Ast.Col(t, i) = 9));
  i := Ast.Next(t, i);
  assert((Ast.Kind(t, i) = Ast.NProcDecl) & (Ast.Line(t, i) = 3) & (Ast.Col(t, i) = 3));
  assert(Ast.Val(t, Ast.Child(t, root, 1)) = 1);

  (* конечная строка процедуры *)
  Start("module M;`  procedure P;`  begin`  end P;`  procedure Q; end Q;`end M.");
  root := ParseDecl.Module(p);
  i := Ast.Child(t, root, 1);
  assert((Ast.Line(t, i) = 2) & (Ast.EndLine(t, i) = 4));
  i := Ast.Next(t, i);
  assert((Ast.Line(t, i) = 5) & (Ast.EndLine(t, i) = 5));

  (* отдельные Decls и Imports *)
  Start("var x: integer; procedure P; end P;");
  root := ParseDecl.Decls(p);
  assert(~PState.Failed(p) & (PState.Kind(p) = Scan.Eof));
  Items(root, s);
  assert(s = "(vdecl x integer) | (procdecl P)");
  Start("begin");
  root := ParseDecl.Decls(p);
  assert((root = Ast.NoNode) & ~PState.Failed(p) & (PState.Kind(p) = Scan.KwBegin));
  Start("import Out, Strings; begin");
  root := ParseDecl.Imports(p);
  Items(root, s);
  assert(s = "(import Out) | (import Strings)");
  assert(PState.Kind(p) = Scan.KwBegin);
  Start("begin");
  root := ParseDecl.Imports(p);
  assert((root = Ast.NoNode) & ~PState.Failed(p) & (PState.Kind(p) = Scan.KwBegin));

  (* много описаний *)
  Start("module M; var a, b, c: integer; procedure P; end P; procedure Q; end Q; end M.");
  root := ParseDecl.Module(p);
  assert(~PState.Failed(p) & (Ast.Count(t) = 8));

  (* запрещённое и ошибки *)
  Fails("module M; procedure P; procedure Q; end Q; end P; end M.");
  FailsAt("module M; procedure P; procedure Q; end Q; end P; end M.", 1, 24);
  FailsAt("module M; procedure (r: T) P; end P; end M.", 1, 21);
  FailsAt("module M; import O := Out; end M.", 1, 20);
  FailsAt("module M; const N- = 1; end M.", 1, 18);
  FailsAt("module M; end N.", 1, 15);
  FailsAt("module M; procedure P; end Q; end M.", 1, 28);
  FailsAt("module M; end M", 1, 16);
  FailsAt("module M; end M. x", 1, 18);
  Fails("");
  Fails("module");
  Fails("module 1;");
  Fails("module M");
  Fails("module M; import; end M.");
  Fails("module M; import Out end M.");
  Fails("module M; import Out,; end M.");
  Fails("module M; const = 1; end M.");
  Fails("module M; const N 1; end M.");
  Fails("module M; const N = ; end M.");
  Fails("module M; const N = 1 end M.");
  Fails("module M; type T; end M.");
  Fails("module M; type T = ; end M.");
  Fails("module M; var x integer; end M.");
  Fails("module M; var x: integer end M.");
  Fails("module M; procedure; end M.");
  Fails("module M; procedure P end P; end M.");
  Fails("module M; procedure P; end P end M.");
  Fails("module M; procedure P(x); end P; end M.");
  Fails("module M; procedure P; begin x := end P; end M.");
  Fails("module M; procedure P; var x end P; end M.");
  Fails("module M; procedure ^ P end M.");
  Fails("module M; begin x := 1; end");
  Fails("var x: integer;");
  Fails("module M; $ end M.");
  Fails("module M; end M. $");

  (* после остановки всё тихо *)
  Start("module M end M.");
  root := ParseDecl.Module(p);
  assert(PState.Failed(p) & (Diag.Errors(d) = 1));
  root := ParseDecl.Module(p);
  root := ParseDecl.Decls(p);
  root := ParseDecl.Imports(p);
  assert((root = Ast.NoNode) & (Diag.Errors(d) = 1));


  (* текст каждой ошибки разбора *)
  bad := 0;
  FailsWith("module M; const C 1; end M.", "= expected");
  FailsWith("module M; type T integer; end M.", "= expected");
  FailsWith("module M; end M", "dot expected");
  FailsWith("module M; begin x := 1 M.", "end expected");
  FailsWith("module M; import 1; end M.", "identifier expected");
  FailsWith("module M; import A := B; end M.", "import aliases are not supported");
  FailsWith("module M; procedure (r: R) P; end P; end M.", "methods are not supported");
  FailsWith("M; end M.", "module expected");
  FailsWith("module 1; end M.", "module name expected");
  FailsWith("module M; end N.", "name after end does not match");
  FailsWith("module M; end .", "name expected after end");
  FailsWith("module M; procedure P; procedure Q; end Q; end P; end M.",
    "nested procedures are not supported");
  FailsWith("module M; var x-: integer; end M.", "read-only export mark is not supported");
  FailsWith("module M; const C* - 1; end M.", "= expected");
  FailsWith("module M end M.", "semicolon expected");
  FailsWith("module M; end M. x", "text after the end of the module");
  FailsWith("module M; end M. (*@ note: a *)", "text after the end of the module");
  FailsWith("module M; end M (*@ note: a *).", "annotation is not allowed here");
  FailsWith("module M; end M. (*@ note: a *)", "text after the end of the module");
  FailsWith("module M; type T = record (*@ a *) x: integer end; end M.",
    "annotation is not allowed here");
  FailsWith("module M; procedure P((*@ a *) x: integer); begin end P; end M.",
    "annotation is not allowed here");
  FailsWith("module M; begin if (*@ a *) b then end end M.", "annotation is not allowed here");
  FailsWith("module M; begin x := 1 (*@ a *); y := 2 end M.", "annotation is not allowed here");
  FailsWith("module M; end M$", "illegal character");
  FailsWith("module M; procedure P; end P$ end M.", "illegal character");
  assert(bad = 0);
  Out.String("ParseDeclTest: OK"); Out.Ln
end ParseDeclTest.
