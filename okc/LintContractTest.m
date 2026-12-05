(*@ module: LintContractTest
    kind: test
    purpose: Тесты контракта LintContract.
*)
module LintContractTest;

import Ast, Diag, LintContract, Out, ParseDecl, PState, Strings;

var
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  src: array 4096 of char;
  nl: array 2 of char;
  msg: array Diag.MaxText of char;
  root, ea, eb, i: integer;
  ta, tb: Ast.Tree;
  long: array 10000 of char;

(*@ purpose: Начать новый текст модуля.
    modifies: state
*)
procedure Begin;
begin
  src[0] := 0X
end Begin;

(*@ purpose: Дописать строку x и перевод строки.
    modifies: state
*)
procedure L(x: array of char);
begin
  Strings.Append(x, src);
  Strings.Append(nl, src)
end L;

(*@ purpose: Разобрать накопленный текст как модуль и выполнить LintContract.Check.
    modifies: state
*)
procedure Run;
begin
  t := Ast.New();
  d := Diag.New();
  p := PState.New(src, t, d);
  root := ParseDecl.Module(p);
  assert(~PState.Failed(p));
  assert(Diag.Total(d) = 0);
  LintContract.Check(t, root, d)
end Run;

(*@ purpose: Проверить, что диагностик нет.
    modifies: state
*)
procedure Clean;
begin
  Run;
  assert(Diag.Total(d) = 0)
end Clean;

(*@ purpose: Проверить, что есть ровно одна диагностика и её текст начинается с rule.
    modifies: state
*)
procedure Only(rule: array of char);
  var pre: array 16 of char;
begin
  Run;
  assert(Diag.Total(d) = 1);
  Diag.GetText(d, 0, msg);
  Strings.Extract(msg, 0, Strings.Length(rule), pre);
  assert(pre = rule)
end Only;

(*@ purpose: Начать модуль с заголовком вида kind, имя M.
    modifies: state
*)
procedure Head(kind: array of char);
begin
  Begin;
  L("(*@ module: M");
  Strings.Append("    kind: ", src); L(kind);
  L("    purpose: x");
  L("*)");
  L("module M;")
end Head;

(*@ purpose: Дописать процедуру F с верными контрактом и телом, кроме строки перед end.
    modifies: state
*)
procedure GoodProc;
begin
  L("(*@ purpose: x");
  L("    pre 20: x > 0");
  L("    post 60: result > 0");
  L("*)");
  L("procedure F*(x: integer): integer;");
  L("  var result: integer;");
  L("begin");
  L("  assert(x > 0, 20);");
  L("  result := x;");
  L("  assert(result > 0, 60);");
  L("  return result");
  L("end F;")
end GoodProc;

begin
  nl[0] := 0AX; nl[1] := 0X;

  (* верный модуль *)
  Head("lib"); GoodProc; L("end M."); Clean;
  Head("lib"); L("end M."); Clean;

  (* P-1 *)
  Head("lib");
  L("procedure F; end F;");
  L("end M."); Only("P-1");

  (* P-8: нет assert, лишний assert, различие, дубликат, не разбирается *)
  Head("lib");
  L("(*@ purpose: x"); L("    pre 20: x > 0"); L("*)");
  L("procedure F(x: integer); begin end F;");
  L("end M."); Only("P-8");
  Head("lib");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer); begin assert(x > 0, 20) end F;");
  L("end M."); Only("P-8");
  Head("lib");
  L("(*@ purpose: x"); L("    pre 20: x > 0"); L("*)");
  L("procedure F(x: integer); begin assert(x >= 0, 20) end F;");
  L("end M."); Only("P-8");
  Head("lib");
  L("(*@ purpose: x"); L("    pre 20: x > 0"); L("*)");
  L("procedure F(x: integer); begin assert(x > 0, 20); assert(x > 0, 20) end F;");
  L("end M."); Only("P-8");
  Head("lib");
  L("(*@ purpose: x"); L("    pre 20: x >"); L("*)");
  L("procedure F(x: integer); begin assert(x > 0, 20) end F;");
  L("end M."); Only("P-8");

  (* выражения сравниваются по дереву: скобки и переносы не мешают *)
  Head("lib");
  L("(*@ purpose: x"); L("    pre 20: (x > 0) &"); L("      (x < 10)"); L("*)");
  L("procedure F(x: integer); begin assert((x > 0) & (x < 10), 20) end F;");
  L("end M."); Clean;

  (* P-12 *)
  Head("lib");
  L("(*@ purpose: x"); L("    pre 20: x > 0"); L("    pre 22: x < 9"); L("*)");
  L("procedure F(x: integer);");
  L("begin assert(x > 0, 20); assert(x < 9, 22) end F;");
  L("end M."); Only("P-12");

  (* P-10 и P-15 *)
  Head("lib");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer); begin if x > 0 then assert(x > 0, 30) end end F;");
  L("end M."); Only("P-10");
  Head("lib");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer); begin assert(x > 0, 5) end F;");
  L("end M."); Only("P-15");
  Head("test");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer); begin assert(x > 0, 5) end F;");
  L("end M."); Clean;
  Head("lib");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer); begin assert(x > 0, 200) end F;");
  L("end M."); Only("P-15");
  Head("lib");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer); begin if x > 0 then assert(false, 120) end end F;");
  L("end M."); Clean;

  (* тело модуля и процедура без аннотации *)
  Head("main");
  L("var i: integer;");
  L("begin while i > 0 do i := i - 1 end");
  L("end M."); Only("C-1");
  Head("main");
  L("begin assert(true, 5)");
  L("end M."); Only("P-15");
  Head("main");
  L("var i: integer;");
  L("begin if i > 0 then assert(true, 30) end");
  L("end M."); Only("P-10");
  Head("state");
  L("begin assert(true, 100)");
  L("end M."); Clean;
  Head("lib");
  L("procedure F(x: integer); begin assert(x > 0, 5) end F;");
  L("end M."); Run; assert(Diag.Total(d) = 2);

  (* C-1 *)
  Head("lib");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer); begin while x > 0 do x := x - 1 end end F;");
  L("end M."); Only("C-1");
  Head("lib");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer);");
  L("begin");
  L("  (*@ invariant -: x >= 0 *)");
  L("  while x > 0 do x := x - 1 end");
  L("end F;");
  L("end M."); Only("C-1");
  Head("lib");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer);");
  L("begin");
  L("  (*@ invariant -: x >= 0");
  L("      variant: x *)");
  L("  while x > 0 do x := x - 1 end;");
  L("  (*@ invariant -: x >= 0");
  L("      variant: x *)");
  L("  repeat x := x + 1 until x > 5");
  L("end F;");
  L("end M."); Clean;
  Head("lib");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer); begin if x > 0 then repeat x := x - 1 until x < 0 end end F;");
  L("end M."); Only("C-1");

  (* опережающее описание: аннотация у procedure ^, у определения её нет *)
  Head("lib");
  L("(*@ purpose: x"); L("    pre 20: x > 0"); L("*)");
  L("procedure ^ F(x: integer);");
  L("procedure F(x: integer); begin assert(x > 0, 20) end F;");
  L("end M."); Clean;
  Head("lib");
  L("(*@ purpose: x"); L("    pre 20: x > 0"); L("*)");
  L("procedure ^ F(x: integer);");
  L("procedure F(x: integer); begin end F;");
  L("end M."); Only("P-8");
  Head("lib");
  L("procedure ^ F(x: integer);");
  L("(*@ purpose: x *)");
  L("procedure F(x: integer); begin end F;");
  L("end M."); Only("P-1");

  (* SameExpr *)
  assert(LintContract.ParseClause("a+b*(c)", ta, ea));
  assert(LintContract.ParseClause("a + b * c", tb, eb));
  assert(LintContract.SameExpr(ta, ea, tb, eb));
  assert(LintContract.ParseClause("a - b", tb, eb) & ~LintContract.SameExpr(ta, ea, tb, eb));
  long := "x";
  for i := 1 to 2500 do Strings.Append("+x", long) end;
  assert(LintContract.ParseClause(long, ta, ea) & LintContract.ParseClause(long, tb, eb));
  assert(~LintContract.SameExpr(ta, ea, tb, eb));

  Out.String("LintContractTest: OK"); Out.Ln
end LintContractTest.
