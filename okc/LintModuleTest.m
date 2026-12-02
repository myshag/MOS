(*@ module: LintModuleTest
    kind: test
    purpose: Тесты контракта LintModule.
*)
module LintModuleTest;

import Ast, Diag, LintModule, Out, ParseDecl, PState, Strings;

var
  t: Ast.Tree;
  d: Diag.List;
  p: PState.Parser;
  src: array 4096 of char;
  msg: array Diag.MaxText of char;
  root, i: integer;

(*@ purpose: Разобрать text (знак ` -- перевод строки) и выполнить LintModule.Check.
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
  LintModule.Check(t, root, d)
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
  Clean("(*@ module: M`kind: lib`purpose: x`*) module M; end M.");
  Clean("(*@ module: M`kind: main`purpose: x`*) module M; import Out, Files, Args; end M.");

  (* M-1 *)
  Only("module M; end M.", "M-1");
  Only("(*@ kind: lib`purpose: x`*) module M; end M.", "M-1");
  Only("(*@ module: N`kind: lib`purpose: x`*) module M; end M.", "M-1");
  Only("(*@ module: M`purpose: x`*) module M; end M.", "M-1");
  Only("(*@ module: M`kind: lab`purpose: x`*) module M; end M.", "M-1");
  Only("(*@ module: M`kind: lib`*) module M; end M.", "M-1");

  (* M-3 *)
  Only("(*@ module: M`kind: lib`purpose: x`*) module M; var x: integer; end M.", "M-3");
  Only("(*@ module: M`kind: adt`purpose: x`*) module M; var x: integer; end M.", "M-3");
  Clean("(*@ module: M`kind: state`purpose: x`*) module M; var x: integer; end M.");
  Clean("(*@ module: M`kind: lib`purpose: x`*) module M; procedure P; var x: integer; begin end P; end M.");

  (* M-6, M-7 *)
  Only("(*@ module: M`kind: lib`purpose: x`*) module M; import Out; end M.", "M-6");
  Only("(*@ module: M`kind: state`purpose: x`*) module M; import Files; end M.", "M-6");
  Clean("(*@ module: M`kind: lib`purpose: x`*) module M; import Strings, Math, Conv; end M.");
  Clean("(*@ module: M`kind: test`purpose: x`*) module M; import Out, Strings, Foo; end M.");
  Only("(*@ module: M`kind: test`purpose: x`*) module M; import Files; end M.", "M-6");
  Only("(*@ module: M`kind: main`purpose: x`*) module M; import SYSTEM; end M.", "M-6");
  Only("(*@ module: M`kind: main`purpose: x`*) module M; import A, B, C, D, E, F, G, H; end M.", "M-7");

  Clean("(*@ module: M`kind: test`purpose: x`*) module M; import A, B, C, D, E, F, G, H; end M.");

  (* L-9, L-10, L-11 *)
  Only("(*@ module: M`kind: state`purpose: x`*) module M; var x*: integer; end M.", "L-9");
  Only("(*@ module: M`kind: lib`purpose: x`*) module M; procedure P; var x: shortint; begin end P; end M.", "L-10");
  Only("(*@ module: M`kind: lib`purpose: x`*) module M; procedure P; begin halt(1) end P; end M.", "L-11");
  Clean("(*@ module: M`kind: main`purpose: x`*) module M; begin halt(1) end M.");

  Out.String("LintModuleTest: OK"); Out.Ln
end LintModuleTest.
