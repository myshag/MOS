(*@ module: CheckExprTest
    kind: test
    purpose: Тесты контракта CheckExpr.
*)
module CheckExprTest;

import Ast, CheckCtx, CheckExpr, Diag, Names, Out, ParseExpr, Predef, PState, Sem, Strings, Symbols,
  Types;

const
  Int = Types.TInt; Long = Types.TLong; Real = Types.TReal; Bool = Types.TBool;
  Chr = Types.TChar; Set = Types.TSet;

var
  n: Names.Table;
  ty: Types.Table;
  sy: Symbols.Table;
  d: Diag.List;
  t: Ast.Tree;
  c: CheckCtx.Ctx;
  p: PState.Parser;
  root, rec, ptr, arr8, arrOpen, arr2, fsig, psig, gsig, hsig, mscope, bad, k: integer;
  big: array 1024 of char;

(*@ purpose: Объявить в области c.scope объект name вида kind с типом typ.
    modifies: state
*)
procedure Declare(name: array of char; kind, typ: integer);
  var o: integer;
begin
  o := Symbols.Add(sy, c.scope, kind, Names.Intern(n, name), typ)
end Declare;

(*@ purpose: Создать константу name типа typ со значением v.
    modifies: state
*)
procedure DeclConst(name: array of char; typ: integer; v: longint);
  var o: integer;
begin
  o := Symbols.Add(sy, c.scope, Symbols.OConst, Names.Intern(n, name), typ);
  Symbols.Set(sy, o, Symbols.FValue, v);
  Symbols.Set(sy, o, Symbols.FAux, 1)
end DeclConst;

(*@ purpose: Подготовить контекст для текста text выражения и разобрать его в root.
    modifies: state
*)
procedure Prepare(text: array of char);
begin
  d := Diag.New();
  t := Ast.New();
  p := PState.New(text, t, d);
  root := ParseExpr.Expr(p);
  assert(~PState.Failed(p));
  c := CheckCtx.New(t, d, n, ty, sy);
  c.firstType := 1;   (* записи окружения теста -- свои: их поля доступны *)
  Declare("i", Symbols.OVar, Int); Declare("l", Symbols.OVar, Long);
  Declare("r", Symbols.OVar, Real); Declare("b", Symbols.OVar, Bool);
  Declare("ch", Symbols.OVar, Chr); Declare("s", Symbols.OVar, Set);
  Declare("a", Symbols.OVar, arr8); Declare("ai", Symbols.OParam, arrOpen);
  Declare("m", Symbols.OVar, arr2);
  Declare("rec", Symbols.OVar, rec); Declare("p", Symbols.OVar, ptr);
  Declare("f", Symbols.OProc, fsig); Declare("q", Symbols.OProc, psig);
  Declare("g", Symbols.OProc, gsig); Declare("h", Symbols.OProc, hsig);
  Declare("R", Symbols.OType, rec);
  Declare("M", Symbols.OModule, Types.NoType);
  Symbols.Set(sy, Symbols.Find(sy, c.scope, Names.Intern(n, "M")), Symbols.FAux, mscope);
  Declare("T", Symbols.OType, Int);
  DeclConst("K", Int, 10); DeclConst("Big", Long, 5000000000);
  DeclConst("Q", Chr, 65); DeclConst("Yes", Bool, 1)
end Prepare;

(*@ purpose: Проверить, что выражение text имеет тип typ и без ошибок.
    modifies: state
*)
procedure T(text: array of char; typ: integer);
  var got: integer; msg: array Diag.MaxText of char;
begin
  Prepare(text);
  got := CheckExpr.Expr(c, root);
  if (got # typ) or (Diag.Errors(d) # 0) then
    Out.String(text); Out.String(" got "); Out.Int(got, 0);
    if Diag.Count(d) > 0 then Diag.GetText(d, 0, msg); Out.String(" "); Out.String(msg) end;
    Out.Ln
  end;
  assert(got = typ);
  assert(Diag.Errors(d) = 0)
end T;

(*@ purpose: Проверить константу: тип typ, значение v.
    modifies: state
*)
procedure C(text: array of char; typ: integer; v: longint);
begin
  T(text, typ);
  assert(Sem.IsConst(c.sem, root));
  assert(Sem.Value(c.sem, root) = v)
end C;

(*@ purpose: Проверить, что выражение text не константа.
    modifies: state
*)
procedure NC(text: array of char; typ: integer);
begin
  T(text, typ);
  assert(~Sem.IsConst(c.sem, root))
end NC;

(*@ purpose: Сверить диагностики с ожиданием: одна ошибка с текстом msg; иначе печать и bad + 1.
    modifies: state
*)
procedure Report(text, msg: array of char);
  var m: array Diag.MaxText of char;
begin
  m[0] := 0X;
  if Diag.Total(d) >= 1 then Diag.GetText(d, 0, m) end;
  if (Diag.Errors(d) # 1) or (m # msg) then
    Out.String(text); Out.String(" -> "); Out.Int(Diag.Errors(d), 0); Out.String(" ");
    Out.String(m); Out.Ln; inc(bad)
  end
end Report;

(*@ purpose: Проверить, что выражение text даёт ровно одну ошибку с текстом msg; несовпадение
      печатается и считается в bad.
    modifies: state
*)
procedure E(text, msg: array of char);
  var got: integer;
begin
  Prepare(text);
  got := CheckExpr.Expr(c, root);
  Report(text, msg)
end E;

(*@ purpose: То же для вызова text, проверенного как вызов собственно процедуры (Call).
    modifies: state
*)
procedure P(text, msg: array of char);
  var got: integer;
begin
  Prepare(text);
  got := CheckExpr.Call(c, root);
  Report(text, msg)
end P;

begin
  n := Names.New(); ty := Types.New(); sy := Symbols.New();
  Predef.Install(n, sy);
  arr8 := Types.Make(ty, Types.KArray, Chr, 8);
  arrOpen := Types.Make(ty, Types.KArray, Int, Types.Open);
  arr2 := Types.Make(ty, Types.KArray, arr8, 3);
  rec := Types.Make(ty, Types.KRecord, Types.NoType, 0);
  Types.AddMember(ty, rec, Names.Intern(n, "x"), Int, 0);
  Types.AddMember(ty, rec, Names.Intern(n, "next"), Types.Make(ty, Types.KPointer, rec, 0), 0);
  ptr := Types.Make(ty, Types.KPointer, rec, 0);
  fsig := Types.Make(ty, Types.KProc, Int, 0);
  Types.AddMember(ty, fsig, Names.Intern(n, "x"), Int, 0);
  psig := Types.Make(ty, Types.KProc, Types.NoType, 0);
  Types.AddMember(ty, psig, Names.Intern(n, "v"), Int, 1);
  gsig := Types.Make(ty, Types.KProc, Int, 0);
  Types.AddMember(ty, gsig, Names.Intern(n, "v"), Int, 1);
  hsig := Types.Make(ty, Types.KProc, ptr, 0);
  mscope := Symbols.NewScope(sy, Symbols.Universe);
  k := Symbols.Add(sy, mscope, Symbols.OVar, Names.Intern(n, "y"), Int);
  Symbols.Set(sy, k, Symbols.FFlags, Symbols.Exported);
  k := Symbols.Add(sy, mscope, Symbols.OVar, Names.Intern(n, "z"), Int);
  bad := 0;
  C("1 + 2", Int, 3);
  C("K * 2", Int, 20);
  C("Big + 1", Long, 5000000001);
  C("7 div 2", Int, 3);
  C("(-7) div 2", Int, -4);
  C("(-7) mod 2", Int, 1);
  C("Q", Chr, 65);
  C("1 < 2", Bool, 1);
  C("Yes & ~Yes", Bool, 0);
  C("{1, 3}", Set, 10);
  C("{0 .. 2}", Set, 7);
  C("len(a)", Int, 8);
  C("max(integer)", Int, 2147483647);
  C("true", Bool, 1);
  C("false or true", Bool, 1);
  C("-2147483648", Int, -2147483648);
  C("-(2147483648)", Int, -2147483648);
  C("-2147483649", Long, -2147483649);
  C("-K", Int, -10);
  C("abs(-5)", Int, 5);
  C("abs(min(integer) + 1)", Int, 2147483647);
  C("odd(3)", Bool, 1);
  C("odd(-3)", Bool, 1);
  C("odd(K)", Bool, 0);
  C('cap("a")', Chr, 65);
  C("cap(Q)", Chr, 65);
  C('cap("1")', Chr, 49);
  C("long(K)", Long, 10);
  C("short(long(K))", Int, 10);
  C("ash(1, 4)", Int, 16);
  C("ash(-1, -1)", Int, -1);
  C("ash(-8, -2)", Int, -2);
  C("ash(7, -1)", Int, 3);
  C("ash(0, 1000)", Int, 0);
  C("ash(1, 30)", Int, 1073741824);
  C("len(m, 0)", Int, 3);
  C("len(m, 1)", Int, 8);
  C('len("abc")', Int, 4);
  C('len("")', Int, 1);
  C("{5 .. 2}", Set, 0);
  T("7 / 2", Real);
  T("1.5E3", Real);
  T("1.0D0", Types.TLongReal);
  T("r * 2.0D0", Types.TLongReal);
  T("l / i", Real);
  NC("ash(i, 2)", Int);
  NC("cap(ch)", Chr);
  NC("len(ai, 0)", Int);
  NC("{i .. 3}", Set);
  NC("p = p", Bool);
  NC("i + 1", Int);
  NC("l + i", Long);
  NC("r * 2.0", Real);
  NC("i < 3", Bool);
  NC("b or b", Bool);
  NC("s + {1}", Set);
  NC("a[1]", Chr);
  NC("m[1][2]", Chr);
  NC("rec.x", Int);
  NC("p.x", Int);
  NC("p.next.x", Int);
  NC("f(1)", Int);
  NC("f(i + 1)", Int);
  NC("ord(ch)", Int);
  NC("chr(i)", Chr);
  NC("abs(i)", Int);
  NC("odd(i)", Bool);
  NC("i in s", Bool);
  NC("ai[0]", Int);
  NC("len(ai)", Int);
  E("undeclared", "undeclared identifier");
  E("i + b", "operands of wrong type");
  E("a[1.5]", "integer index expected");
  E("a[i][i]", "too many indices");
  E("a[8]", "index out of range");
  E("rec.nosuch", "no such field");
  E("p.x.y", "record expected");
  E("i.x", "record expected");
  E("R.x", "selector applied to a type");
  E("abs.x", "invalid selector");
  E("M.z", "name is not exported by the module");
  E("M.w", "name is not exported by the module");
  E("M", "value expected");
  E("abs", "value expected");
  E("R", "type name used as a value");
  E("i^", "pointer expected");
  E("~i", "operand of wrong type");
  E("-b", "operand of wrong type");
  E("1 div 0", "division by zero");
  E("max(integer) + 1", "constant overflow");
  E("max(longint) + 1", "constant expression is not computable");
  E("{32}", "set element out of range");
  E("{r}", "integer expected");
  E("f(1, 2)", "wrong number of arguments");
  E("f(r)", "argument does not match the parameter");
  E("g(1)", "variable expected for a var parameter");
  E("q(i)", "procedure has no value");
  E("i(1)", "procedure expected");
  E("abs(i, i)", "wrong number of arguments");
  E("abs(b)", "numeric argument expected");
  E("chr(r)", "integer argument expected");
  E("odd(l)", "integer argument expected"); E("chr(l)", "integer argument expected");
  E("chr(300)", "character code out of range");
  E("ord(1)", "character expected");
  E("len(i)", "array expected");
  E("long(b)", "argument of wrong type");
  E("max(R)", "basic type expected");
  E("max(i)", "type name expected");
  E("max(i, b)", "wrong number of arguments");
  E("entier(i)", "real argument expected");
  E("odd(r)", "integer argument expected");
  E("cap(i)", "character expected");
  (* имена типов, модулей и встроенных не значения *)
  E("abs(integer)", "type name used as a value");
  E("abs(M)", "value expected");
  E("ord(len)", "value expected");
  E("len(R)", "type name used as a value");
  P("inc(T)", "type name used as a value");
  (* сравнение записей и массивов *)
  E("rec = rec", "operands of wrong type");
  NC("m[0] = m[1]", Bool);
  E("ai # ai", "operands of wrong type");
  (* переполнение унарных операций и встроенных *)
  E("-min(integer)", "constant overflow");
  E("-min(longint)", "constant overflow");
  E("abs(min(integer))", "constant overflow");
  E("abs(min(longint))", "constant overflow");
  E("short(Big)", "constant overflow");
  E("ash(1, 31)", "constant overflow");
  E("ash(l, 1)", "argument of wrong type");
  E("ash(1)", "wrong number of arguments");
  (* len с размерностью *)
  E("len(m, i)", "constant expected");
  E("len(m, 2)", "invalid dimension");
  E("len(m, -1)", "invalid dimension");
  E("len(m, 1.0)", "integer argument expected");
  E('len("ab", 1)', "invalid dimension");
  (* множества и incl *)
  E("{35 .. 2}", "set element out of range");
  E("{i .. 32}", "set element out of range");
  P("incl(s, 32)", "set element out of range");
  P("excl(s, -1)", "set element out of range");
  (* второй аргумент inc и dec *)
  P("inc(i, l)", "argument of wrong type");
  P("dec(i, Big)", "constant out of range");
  P("inc(ch)", "integer argument expected");
  P("assert(i)", "argument of wrong type");
  P("assert(b, i)", "constant expected");
  P("inc(1)", "variable expected");
  P("inc(i, r)", "integer argument expected");
  P("incl(s + {1}, 2)", "variable expected");
  P("new(i)", "argument of wrong type");
  P("new(h())", "variable expected");
  P("new()", "wrong number of arguments");
  P("new(p, 3)", "wrong number of arguments");
  P("copy(1, a)", "string expected");
  P('copy("x", i)', "variable array of char expected");
  big := "'";
  for k := 1 to CheckCtx.MaxStrLen + 1 do Strings.Append("a", big) end;
  Strings.Append("'", big);
  E(big, "string literal is too long");
  assert(bad = 0);
  Out.String("CheckExprTest: OK"); Out.Ln
end CheckExprTest.
