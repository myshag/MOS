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

(*@ purpose: Разобрать накопленный текст и выполнить LintModule.Check.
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
  LintModule.Check(t, root, d)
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
  Put("(*@ module: M`kind: lib`purpose: x`*) module M; end M.");
  Clean;
  Put("(*@ module: M`kind: main`purpose: x`*) module M; import Out, Files, Args; end ");
  Add("M.");
  Clean;

  (* M-1 *)
  Put("module M; end M.");
  Only("M-1");
  Put("(*@ kind: lib`purpose: x`*) module M; end M.");
  Only("M-1");
  Put("(*@ module: N`kind: lib`purpose: x`*) module M; end M.");
  Only("M-1");
  Put("(*@ module: M`purpose: x`*) module M; end M.");
  Only("M-1");
  Put("(*@ module: M`kind: lab`purpose: x`*) module M; end M.");
  Only("M-1");
  Put("(*@ module: M`kind: lib`*) module M; end M.");
  Only("M-1");

  (* M-3 *)
  Put("(*@ module: M`kind: lib`purpose: x`*) module M; var x: integer; end M.");
  Only("M-3");
  Put("(*@ module: M`kind: adt`purpose: x`*) module M; var x: integer; end M.");
  Only("M-3");
  Put("(*@ module: M`kind: state`purpose: x`*) module M; var x: integer; end M.");
  Clean;
  Put("(*@ module: M`kind: lib`purpose: x`*) module M; procedure P; var x: integer; ");
  Add("begin end P; end M.");
  Clean;

  (* M-6, M-7 *)
  Put("(*@ module: M`kind: lib`purpose: x`*) module M; import Out; end M.");
  Only("M-6");
  Put("(*@ module: M`kind: state`purpose: x`*) module M; import Files; end M.");
  Only("M-6");
  Put("(*@ module: M`kind: lib`purpose: x`*) module M; import Strings, Math, Conv; ");
  Add("end M.");
  Clean;
  Put("(*@ module: M`kind: test`purpose: x`*) module M; import Out, Strings, Foo; ");
  Add("end M.");
  Clean;
  Put("(*@ module: M`kind: test`purpose: x`*) module M; import Files; end M.");
  Only("M-6");
  Put("(*@ module: M`kind: main`purpose: x`*) module M; import SYSTEM; end M.");
  Only("M-6");
  Put("(*@ module: M`kind: main`purpose: x`*) module M; import Machine; end M.");
  Only("M-6");
  Put("(*@ module: M`kind: io`purpose: x`*) module M; import Machine; end M.");
  Only("M-6");
  Put("(*@ module: M`kind: system`purpose: x`*) module M; import Machine, Out, Files; ");
  Add("end M.");
  Clean;
  Put("(*@ module: M`kind: main`purpose: x`*) module M; import A, B, C, D, E, F, G, ");
  Add("H; end M.");
  Only("M-7");

  Put("(*@ module: M`kind: test`purpose: x`*) module M; import A, B, C, D, E, F, G, ");
  Add("H; end M.");
  Clean;

  (* L-9, L-10, L-11 *)
  Put("(*@ module: M`kind: state`purpose: x`*) module M; var x*: integer; end M.");
  Only("L-9");
  Put("(*@ module: M`kind: lib`purpose: x`*) module M; procedure P; var x: shortint; ");
  Add("begin end P; end M.");
  Only("L-10");
  Put("(*@ module: M`kind: lib`purpose: x`*) module M; procedure P; begin halt(1) ");
  Add("end P; end M.");
  Only("L-11");
  Put("(*@ module: M`kind: main`purpose: x`*) module M; begin halt(1) end M.");
  Clean;

  (* K-16, K-17, виды task, service, deploy *)
  Put("(*@ module: M`kind: lib`purpose: x`*) module M; procedure P; ");
  Add("begin if receive(c, m) then end end P; end M.");
  Only("K-16");
  Put("(*@ module: M`kind: state`purpose: x`*) module M; procedure P; ");
  Add("begin select | closed(c): else end end P; end M.");
  Only("K-16");
  Put("(*@ module: M`kind: lib`purpose: x`*) module M; procedure P; ");
  Add("begin if closed(c) then channel(c, s) end end P; end M.");
  Clean;
  Put("(*@ module: M`kind: task`purpose: x`*) module M; import Out; procedure P; ");
  Add("begin send(c, m) end P; end M.");
  Clean;
  Put("(*@ module: M`kind: task`purpose: x`*) module M; (*@ purpose: x`modifies: -`*) ");
  Add("procedure P; begin send(c, m) end P; end M.");
  Only("K-17");
  Put("(*@ module: M`kind: task`purpose: x`*) module M; (*@ purpose: x`modifies: s^, io`*) ");
  Add("procedure P; begin send(c, m) end P; end M.");
  Clean;
  Put("(*@ module: M`kind: main`purpose: x`*) module M; (*@ purpose: x`modifies: ioCount`*) ");
  Add("procedure P; begin spawn Q() end P; end M.");
  Only("K-17");
  Put("(*@ module: M`kind: lib`purpose: x`*) module M; (*@ purpose: x`modifies: -`*) ");
  Add("procedure P; begin x := closed(c) end P; end M.");
  Only("K-17");
  Put("(*@ module: M`kind: task`purpose: x`*) module M; var x: integer; end M.");
  Only("M-3");
  Put("(*@ module: M`kind: service`purpose: x`invariant 100: Valid`*) module M; import Out; ");
  Add("const errUnavailable* = 9; var x: integer; procedure Valid(): boolean; ");
  Add("begin return true end Valid; procedure P*(var err: integer); begin end P; end M.");
  Clean;

  (* V-2, V-3, V-10 *)
  Put("(*@ module: M`kind: service`purpose: x`invariant 100: Valid`*) module M; ");
  Add("const errUnavailable = 9; procedure Valid(): boolean; ");
  Add("begin return true end Valid; procedure P*(var err: integer); begin end P; end M.");
  Only("V-2");
  Put("(*@ module: M`kind: service`purpose: x`invariant 100: Valid`*) module M; ");
  Add("const errUnavailable* = 9; procedure Valid(): boolean; ");
  Add("begin return true end Valid; procedure P*(err: integer); begin end P; end M.");
  Only("V-2");
  Put("(*@ module: M`kind: service`purpose: x`invariant 100: Valid`*) module M; ");
  Add("const errUnavailable* = 9; procedure Valid(): boolean; begin return true end Valid; ");
  Add("procedure P*(var err: integer; x: integer); begin end P; procedure Q; begin end Q; ");
  Add("end M.");
  Only("V-2");
  Put("(*@ module: M`kind: service`purpose: x`invariant 100: Valid`*) module M; ");
  Add("const errUnavailable* = 9; procedure P*(var err: integer); begin end P; end M.");
  Only("V-3");
  Put("(*@ module: M`kind: service`purpose: x`*) module M; ");
  Add("const errUnavailable* = 9; procedure Valid(): boolean; ");
  Add("begin return true end Valid; procedure P*(var err: integer); begin end P; end M.");
  Only("V-3");
  Put("(*@ module: M`kind: service`purpose: x`invariant 100: Valid`*) module M; ");
  Add("const errUnavailable* = 9; procedure Valid(): boolean; begin return true end Valid; ");
  Add("procedure P*(var err: integer); begin spawn Q() end P; end M.");
  Only("V-10");
  Put("(*@ module: M`kind: deploy`purpose: x`*) module M; import Out; end M.");
  Only("M-6");

  (* V-15 *)
  Put("(*@ module: M`kind: service`purpose: x`path: /dev/net`invariant 100: Valid`*) module M; ");
  Add("const errUnavailable* = 9; procedure Valid(): boolean; ");
  Add("begin return true end Valid; procedure P*(var err: integer); begin end P; end M.");
  Clean;
  Put("(*@ module: M`kind: service`purpose: x`path: dev net`invariant 100: Valid`*) module M; ");
  Add("const errUnavailable* = 9; procedure Valid(): boolean; ");
  Add("begin return true end Valid; procedure P*(var err: integer); begin end P; end M.");
  Only("V-15");
  Put("(*@ module: M`kind: lib`purpose: x`path: /dev/net`*) module M; end M.");
  Only("V-15");

  Out.String("LintModuleTest: OK"); Out.Ln
end LintModuleTest.
