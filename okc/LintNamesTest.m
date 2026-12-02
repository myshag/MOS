(*@ module: LintNamesTest
    kind: test
    purpose: Тесты контракта LintNames.
*)
module LintNamesTest;

import Ast, Diag, LintNames, Out, ParseDecl, PState, Strings;

var
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  src: array 4096 of char;
  msg: array Diag.MaxText of char;
  root, i: integer;

(*@ purpose: Разобрать text (знак ` -- перевод строки) и выполнить LintNames.Check.
    modifies: state
*)
procedure Run(text: array of char);
begin
  copy(text, src);
  for i := 0 to Strings.Length(src) - 1 do
    if src[i] = "`" then src[i] := 0AX end
  end;
  t := Ast.New();
  d := Diag.New();
  p := PState.New(src, t, d);
  root := ParseDecl.Module(p);
  assert(~PState.Failed(p));
  assert(Diag.Total(d) = 0);
  LintNames.Check(t, root, d)
end Run;

(*@ purpose: Проверить, что модуль text чист.
    modifies: state
*)
procedure Clean(text: array of char);
begin
  Run(text);
  assert(Diag.Total(d) = 0)
end Clean;

(*@ purpose: Проверить, что есть ровно одна диагностика и её текст начинается с rule.
    modifies: state
*)
procedure Only(text, rule: array of char);
  var pre: array 16 of char;
begin
  Run(text);
  assert(Diag.Total(d) = 1);
  Diag.GetText(d, 0, msg);
  Strings.Extract(msg, 0, Strings.Length(rule), pre);
  assert(pre = rule)
end Only;

begin
  Clean("module M; const N = 1; type T = integer; var x: T; procedure P(a: T); end P; end M.");
  Clean("module M; const ok = 0; errRange = 1; end M.");

  (* L-12 *)
  Only("module M; var x: integer; const N = 1; end M.", "L-12");
  Only("module M; procedure P; end P; var x: integer; end M.", "L-12");
  Only("module M; type T = integer; const N = 1; end M.", "L-12");
  Only("module M; procedure P; var x: integer; const N = 1; begin end P; end M.", "L-12");
  Clean("module M; const A = 1; B = 2; var x: integer; y: integer; procedure P; end P; end M.");

  (* L-18 *)
  Only("module M; var Count: integer; end M.", "L-18");
  Only("module M; const n = 1; end M.", "L-18");
  Only("module M; type t = integer; end M.", "L-18");
  Only("module M; procedure p; end p; end M.", "L-18");
  Only("module M; procedure P(X: integer); end P; end M.", "L-18");
  Only("module M; type T = record Size: integer end; end M.", "L-18");
  Only("module m; end m.", "L-18");
  Only("module M; const error = 1; end M.", "L-18");

  (* L-16 *)
  Only("module M; var x: integer; procedure P; var x: integer; begin end P; end M.", "L-16");
  Only("module M; var n: integer; procedure P(n: integer); begin end P; end M.", "L-16");
  Only("module M; procedure P(len: integer); begin end P; end M.", "L-16");
  Only("module M; const ok = 0; procedure P; var ok: integer; begin end P; end M.", "L-16");
  Clean("module M; procedure P; var result: integer; begin end P; end M.");

  Out.String("LintNamesTest: OK"); Out.Ln
end LintNamesTest.
