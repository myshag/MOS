(*@ module: LintSizeTest
    kind: test
    purpose: Тесты контракта LintSize.
*)
module LintSizeTest;

import Ast, Diag, LintSize, Out, ParseDecl, PState, Strings;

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

(*@ purpose: Разобрать накопленный текст и выполнить LintSize.Check.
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
  LintSize.Check(t, root, d)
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
  Put("module M; procedure P; begin end P; end M.");
  Clean;
  Put("module M; procedure P(a, b, c, d, e, f: integer); end P; end M.");
  Clean;
  Put("module M; procedure P(a, b, c, d, e, f, g: integer); end P; end M.");
  Only("S-2");
  Put("module M; procedure P; begin if c then if c then if c then x := 1 end end end ");
  Add("end P; end M.");
  Clean;
  Put("module M; procedure P; begin if c then if c then if c then if c then x := 1 ");
  Add("end end end end end P; end M.");
  Only("S-2");
  Put("module M; procedure P; begin if a then x := 1 elsif b then x := 2 elsif c ");
  Add("then x := 3 elsif e then x := 4 else x := 5 end end P; end M.");
  Clean;
  Put("module M; procedure P; begin if a then x := 1 elsif b then if c then if e ");
  Add("then x := 2 end end end end P; end M.");
  Clean;
  Put("module M; procedure P; begin while a do repeat for i := 1 to 2 do case x of ");
  Add("1: y := 1 else y := 2 end end until b end end P; end M.");
  Only("S-2");
  Put("module M; procedure P;`  begin`  end P; end M.");
  Clean;
  Put("module M; procedure ");
  Add("P;```````````````````````````````````````````````````````````` begin end P; ");
  Add("end M.");
  Only("S-2");
  Put("module M; procedure A*; end A; procedure B*; end B; procedure C*; end C; ");
  Add("procedure D*; end D; procedure E*; end E; procedure F*; end F; procedure G*; ");
  Add("end G; procedure H*; end H; procedure I*; end I; procedure J*; end J; ");
  Add("procedure K*; end K; procedure L*; end L; end M.");
  Clean;
  Put("module M; procedure A*; end A; procedure B*; end B; procedure C*; end C; ");
  Add("procedure D*; end D; procedure E*; end E; procedure F*; end F; procedure G*; ");
  Add("end G; procedure H*; end H; procedure I*; end I; procedure J*; end J; ");
  Add("procedure K*; end K; procedure L*; end L; procedure N*; end N; end M.");
  Only("S-1");

  Out.String("LintSizeTest: OK"); Out.Ln
end LintSizeTest.
