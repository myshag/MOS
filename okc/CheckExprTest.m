(*@ module: CheckExprTest
    kind: test
    purpose: Тесты контракта CheckExpr.
*)
module CheckExprTest;

import Ast, CheckCtx, CheckExpr, Diag, Names, Out, ParseExpr, Predef, PState, Sem, Symbols, Types;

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
  root, rec, ptr, arr8, arrOpen, arr2, fsig, psig: integer;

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
  Declare("i", Symbols.OVar, Int); Declare("l", Symbols.OVar, Long);
  Declare("r", Symbols.OVar, Real); Declare("b", Symbols.OVar, Bool);
  Declare("ch", Symbols.OVar, Chr); Declare("s", Symbols.OVar, Set);
  Declare("a", Symbols.OVar, arr8); Declare("ai", Symbols.OParam, arrOpen);
  Declare("m", Symbols.OVar, arr2);
  Declare("rec", Symbols.OVar, rec); Declare("p", Symbols.OVar, ptr);
  Declare("f", Symbols.OProc, fsig); Declare("q", Symbols.OProc, psig);
  Declare("T", Symbols.OType, Int);
  DeclConst("K", Int, 10); DeclConst("Big", Long, 5000000000);
  DeclConst("Q", Chr, 65); DeclConst("Yes", Bool, 1)
end Prepare;

(*@ purpose: Проверить, что выражение text имеет тип typ и без ошибок.
    modifies: state
*)
procedure T(text: array of char; typ: integer);
  var got: integer; msg: array 80 of char;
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
  if Sem.Value(c.sem, root) # v then Out.String(text); Out.Int(short(Sem.Value(c.sem, root)), 0); Out.Ln end;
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

(*@ purpose: Проверить, что text даёт ровно одну ошибку.
    modifies: state
*)
procedure E(text: array of char);
  var got: integer;
begin
  Prepare(text);
  got := CheckExpr.Expr(c, root);
  if Diag.Errors(d) # 1 then
    Out.String(text); Out.String(" got "); Out.Int(got, 0);
    Out.String(" errors "); Out.Int(Diag.Errors(d), 0); Out.Ln
  end;
  assert(Diag.Errors(d) = 1)
end E;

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
  E("undeclared");
  E("i + b");
  E("a[1.5]");
  E("a[i][i]");
  E("rec.nosuch");
  E("f(1, 2)");
  E("f(r)");
  E("q(i)");
  E("i(1)");
  E("~i");
  E("-b");
  E("1 div 0");
  E("p.x.y");
  E("i.x");
  Out.String("CheckExprTest: OK"); Out.Ln
end CheckExprTest.
