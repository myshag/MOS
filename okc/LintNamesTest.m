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

(*@ purpose: Начать текст модуля строкой text (знак ` -- перевод строки).
    modifies: state
*)
procedure Put(text: array of char);
begin
  copy(text, src)
end Put;

(*@ purpose: Дописать к тексту модуля строку text.
    modifies: state
*)
procedure Add(text: array of char);
begin
  Strings.Append(text, src)
end Add;

(*@ purpose: Разобрать накопленный текст и выполнить LintNames.Check.
    modifies: state
*)
procedure Run;
begin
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

(*@ purpose: Проверить, что накопленный модуль чист.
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

begin
  Put("module M; const N = 1; type T = integer; var x: T; procedure P(a: T); end P; ");
  Add("end M.");
  Clean;
  Put("module M; const ok = 0; errRange = 1; end M.");
  Clean;

  (* L-12 *)
  Put("module M; var x: integer; const N = 1; end M.");
  Only("L-12");
  Put("module M; procedure P; end P; var x: integer; end M.");
  Only("L-12");
  Put("module M; type T = integer; const N = 1; end M.");
  Only("L-12");
  Put("module M; procedure P; var x: integer; const N = 1; begin end P; end M.");
  Only("L-12");
  Put("module M; const A = 1; B = 2; var x: integer; y: integer; procedure P; end P; ");
  Add("end M.");
  Clean;
  Put("module M; const A = 1; const B = 2; end M.");
  Only("L-12");
  Put("module M; var x: integer; var y: integer; end M.");
  Only("L-12");
  Put("module M; procedure P; type T = integer; type U = char; begin end P; end M.");
  Only("L-12");
  Put("module M; const A = 1; (*@ note *) B = 2; type T = integer; var x: integer; end M.");
  Clean;

  (* L-18 *)
  Put("module M; var Count: integer; end M.");
  Only("L-18");
  Put("module M; const n = 1; end M.");
  Only("L-18");
  Put("module M; type t = integer; end M.");
  Only("L-18");
  Put("module M; procedure p; end p; end M.");
  Only("L-18");
  Put("module M; procedure P(X: integer); end P; end M.");
  Only("L-18");
  Put("module M; type T = record Size: integer end; end M.");
  Only("L-18");
  Put("module m; end m.");
  Only("L-18");
  Put("module M; const error = 1; end M.");
  Only("L-18");

  (* L-16 *)
  Put("module M; var x: integer; procedure P; var x: integer; begin end P; end M.");
  Only("L-16");
  Put("module M; var n: integer; procedure P(n: integer); begin end P; end M.");
  Only("L-16");
  Put("module M; procedure P(len: integer); begin end P; end M.");
  Only("L-16");
  Put("module M; const ok = 0; procedure P; var ok: integer; begin end P; end M.");
  Only("L-16");
  Put("module M; procedure P; var result: integer; begin end P; end M.");
  Clean;

  Out.String("LintNamesTest: OK"); Out.Ln
end LintNamesTest.
