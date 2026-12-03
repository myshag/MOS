(*@ module: CheckStmtTest
    kind: test
    purpose: Тесты контракта CheckStmt (и проверок CheckSimple, CheckCase, CheckFor).
*)
module CheckStmtTest;

import Ast, CheckCtx, CheckStmt, Diag, Names, Out, ParseStmt, Predef, PState, Symbols, Types;

const
  Int = Types.TInt; Long = Types.TLong; Real = Types.TReal; Bool = Types.TBool;
  Chr = Types.TChar; Set = Types.TSet;
  NoProc = 0; InFunc = 1; InProc = 2;

var
  n: Names.Table;
  ty: Types.Table;
  sy: Symbols.Table;
  d: Diag.List;
  t: Ast.Tree;
  c: CheckCtx.Ctx;
  p: PState.Parser;
  first, rec, ptr, arr8, arrOpen, arr2, fsig, psig, p0sig, bad: integer;

(*@ purpose: Объявить в области c.scope объект name вида kind с типом typ; вернуть его.
    modifies: state
*)
procedure Declare(name: array of char; kind, typ: integer): integer;
  var result: integer;
begin
  result := Symbols.Add(sy, c.scope, kind, Names.Intern(n, name), typ);
  return result
end Declare;

(*@ purpose: Объявить константу name типа typ со значением v.
    modifies: state
*)
procedure DeclConst(name: array of char; typ: integer; v: longint);
  var o: integer;
begin
  o := Declare(name, Symbols.OConst, typ);
  Symbols.Set(sy, o, Symbols.FValue, v);
  Symbols.Set(sy, o, Symbols.FAux, 1)
end DeclConst;

(*@ purpose: Разобрать text как последовательность операторов и проверить её внутри процедуры
      вида where (NoProc, InFunc -- функция integer, InProc -- собственно процедура).
    modifies: state
*)
procedure Run(text: array of char; where: integer);
  var o: integer;
begin
  d := Diag.New();
  t := Ast.New();
  p := PState.New(text, t, d);
  first := ParseStmt.Seq(p);
  if PState.Failed(p) or (Diag.Errors(d) # 0) then Out.String(text); Out.Ln end;
  assert(~PState.Failed(p) & (Diag.Errors(d) = 0));
  c := CheckCtx.New(t, d, n, ty, sy);
  c.firstType := 1;   (* записи окружения теста -- свои: их поля доступны *)
  o := Declare("i", Symbols.OVar, Int); o := Declare("l", Symbols.OVar, Long);
  o := Declare("r", Symbols.OVar, Real); o := Declare("b", Symbols.OVar, Bool);
  o := Declare("ch", Symbols.OVar, Chr); o := Declare("s", Symbols.OVar, Set);
  o := Declare("a", Symbols.OVar, arr8); o := Declare("ai", Symbols.OParam, arrOpen);
  o := Declare("m", Symbols.OVar, arr2); o := Declare("vp", Symbols.OVarParam, Int);
  o := Declare("rec", Symbols.OVar, rec); o := Declare("p", Symbols.OVar, ptr);
  o := Declare("f", Symbols.OProc, fsig); o := Declare("q", Symbols.OProc, psig);
  o := Declare("P", Symbols.OProc, p0sig);
  o := Declare("R", Symbols.OType, rec);
  DeclConst("K", Int, 10); DeclConst("Big", Long, 5000000000);
  if where = InFunc then c.proc := Symbols.Find(sy, c.scope, Names.Intern(n, "f"))
  elsif where = InProc then c.proc := Symbols.Find(sy, c.scope, Names.Intern(n, "q"))
  end;
  CheckStmt.Seq(c, Ast.Count(t), first)
end Run;

(*@ purpose: Проверить, что text проходит без ошибок; иначе печать и bad + 1.
    modifies: state
*)
procedure Ok(text: array of char; where: integer);
  var m: array Diag.MaxText of char;
begin
  Run(text, where);
  if Diag.Errors(d) # 0 then
    Diag.GetText(d, 0, m);
    Out.String(text); Out.String(" -> "); Out.String(m); Out.Ln; inc(bad)
  end
end Ok;

(*@ purpose: Проверить, что text даёт ровно одну ошибку с текстом msg; иначе печать и bad + 1.
    modifies: state
*)
procedure Bad(text: array of char; where: integer; msg: array of char);
  var m: array Diag.MaxText of char;
begin
  Run(text, where);
  m[0] := 0X;
  if Diag.Total(d) >= 1 then Diag.GetText(d, 0, m) end;
  if (Diag.Errors(d) # 1) or (m # msg) then
    Out.String(text); Out.String(" -> "); Out.Int(Diag.Errors(d), 0); Out.String(" ");
    Out.String(m); Out.Ln; inc(bad)
  end
end Bad;

begin
  bad := 0;
  n := Names.New(); ty := Types.New(); sy := Symbols.New();
  Predef.Install(n, sy);
  arr8 := Types.Make(ty, Types.KArray, Chr, 8);
  arrOpen := Types.Make(ty, Types.KArray, Int, Types.Open);
  arr2 := Types.Make(ty, Types.KArray, arr8, 3);
  rec := Types.Make(ty, Types.KRecord, Types.NoType, 0);
  Types.AddMember(ty, rec, Names.Intern(n, "x"), Int, 0);
  ptr := Types.Make(ty, Types.KPointer, rec, 0);
  fsig := Types.Make(ty, Types.KProc, Int, 0);
  Types.AddMember(ty, fsig, Names.Intern(n, "x"), Int, 0);
  psig := Types.Make(ty, Types.KProc, Types.NoType, 0);
  Types.AddMember(ty, psig, Names.Intern(n, "v"), Int, 1);
  p0sig := Types.Make(ty, Types.KProc, Types.NoType, 0);

  (* правильные операторы *)
  Ok('i := 1; l := i; r := i; ch := "a"; a := "abc"; b := i < 2; vp := K', NoProc);
  Ok("rec.x := 1; p.x := 2; p := nil; ai[0] := 1; a[1] := m[0][1]; a := m[2]", NoProc);
  Ok("q(i); inc(i); P; P(); new(p); copy(a, m[1])", NoProc);
  Ok("if b then i := 1 elsif i > 2 then i := 2 else i := 3 end", NoProc);
  Ok("while i < 10 do inc(i) end; repeat dec(i) until i = 0", NoProc);
  Ok("for i := 0 to 9 do inc(l) end; for l := 10 to 0 by -2 do end; for vp := 1 to K do end",
    NoProc);
  Ok("case i of 1: i := 2 | 3 .. 5, 7: | K: else end", NoProc);
  Ok('case ch of "a" .. "z": | "0", 0X: else i := 0 end', NoProc);
  Ok("i := 1; return i + 1", InFunc);
  Ok("return K", InFunc);
  Ok("", NoProc);

  (* присваивание *)
  Bad("i := b", NoProc, "incompatible assignment");
  Bad("i := l", NoProc, "incompatible assignment");
  Bad('a := "too long text"', NoProc, "incompatible assignment");
  Bad("K := 1", NoProc, "variable expected");
  Bad("f := f", NoProc, "variable expected");
  Bad("ai := ai", NoProc, "cannot assign to an open array");
  Bad("R := rec", NoProc, "type name used as a value");
  Bad("i := undeclared", NoProc, "undeclared identifier");
  (* вызов *)
  Bad("f(1)", NoProc, "function result is not used");
  Bad("len(a)", NoProc, "function result is not used");
  Bad("i(1)", NoProc, "procedure expected");
  (* условия *)
  Bad("if i then end", NoProc, "boolean expression expected");
  Bad("if b then elsif 1 then end", NoProc, "boolean expression expected");
  Bad("while 1 do end", NoProc, "boolean expression expected");
  Bad("repeat until i", NoProc, "boolean expression expected");
  (* вложенные операторы проверяются *)
  Bad("if b then i := b end", NoProc, "incompatible assignment");
  Bad("if b then elsif b then else i := b end", NoProc, "incompatible assignment");
  Bad("while b do case i of 1: i := b else end end", NoProc, "incompatible assignment");
  Bad("repeat for i := 0 to 1 do i := b end until b", NoProc, "incompatible assignment");
  Bad("case i of 1: else i := b end", NoProc, "incompatible assignment");
  (* for *)
  Bad("for r := 0 to 1 do end", NoProc, "integer variable expected");
  Bad("for K := 0 to 1 do end", NoProc, "integer variable expected");
  Bad("for f := 0 to 1 do end", NoProc, "integer variable expected");
  Bad("for x := 0 to 1 do end", NoProc, "undeclared identifier");
  Bad("for i := 0 to 1.5 do end", NoProc, "for limit of wrong type");
  Bad("for i := l to 1 do end", NoProc, "for limit of wrong type");
  Bad("for i := 0 to 9 by 0 do end", NoProc, "zero step");
  Bad("for i := 0 to 9 by i do end", NoProc, "integer constant expected");
  Bad("for i := 0 to 9 by 1.0 do end", NoProc, "integer constant expected");
  Bad("for i := 0 to 9 by Big do end", NoProc, "constant out of range");
  (* case *)
  Bad("case r of else end", NoProc, "integer or character expected");
  Bad("case i of i: else end", NoProc, "constant expected");
  Bad('case i of "a": else end', NoProc, "case label of wrong type");
  Bad("case ch of 1: else end", NoProc, "case label of wrong type");
  Bad("case i of 5 .. 1: else end", NoProc, "empty case label range");
  Bad("case i of 1, 1: else end", NoProc, "duplicate case label");
  Bad("case i of 1 .. 5: | 3: else end", NoProc, "duplicate case label");
  Bad('case ch of "a" .. "z": | "m": else end', NoProc, "duplicate case label");
  (* return *)
  Bad("return 1", NoProc, "return outside a function");
  Bad("return 1", InProc, "return outside a function");
  Bad("return b", InFunc, "incompatible return value");
  Bad("return", InFunc, "return value expected");
  assert(bad = 0);
  Out.String("CheckStmtTest: OK"); Out.Ln
end CheckStmtTest.
