(*@ module: LintFrameTest
    kind: test
    purpose: Тесты контракта LintFrame.
*)
module LintFrameTest;

import Ast, Diag, LintFrame, Out, ParseDecl, PState, Strings;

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

(*@ purpose: Разобрать накопленный текст и выполнить LintFrame.Check.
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
  LintFrame.Check(t, root, d)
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
  (* целый корректный кадр *)
  Put("module M; (*@ purpose: x`pre 20: x > 0`pre 21: x < 9`old o: x + 1`post 60: x ");
  Add("= o`post 61: x > 0`modifies: -`*) procedure P(x: integer); var o: integer; ");
  Add("begin assert(x > 0, 20); assert(x < 9, 21); o := x + 1; x := o; assert(x = o, ");
  Add("60); assert(x > 0, 61) end P; end M.");
  Clean;
  Put("module M; (*@ purpose: x`modifies: -`*) procedure P; begin end P; end M.");
  Clean;
  Put("module M; (*@ purpose: x`post 60: result = 1`modifies: -`*) procedure F*(): ");
  Add("integer; var result: integer; begin result := 1; assert(result = 1, 60); ");
  Add("return result end F; end M.");
  Clean;
  Put("module M; (*@ purpose: x`modifies: -`*) procedure F(): integer; begin return ");
  Add("1 end F; end M.");
  Clean;

  (* порядок кадра *)
  Put("module M; (*@ purpose: x`pre 20: x > 0`modifies: -`*) procedure P(x: ");
  Add("integer); begin x := 1; assert(x > 0, 20) end P; end M.");
  Only("P-8");
  Put("module M; (*@ purpose: x`post 60: x > 0`modifies: x`*) procedure P(var x: ");
  Add("integer); begin assert(x > 0, 60); x := 1 end P; end M.");
  Only("P-8");
  Put("module M; (*@ purpose: x`pre 20: x > 0`pre 21: x < 9`modifies: -`*) procedure ");
  Add("P(x: integer); begin assert(x < 9, 21); assert(x > 0, 20) end P; end M.");
  Only("P-8");
  Put("module M; (*@ purpose: x`modifies: -`*) procedure P(x: integer); begin ");
  Add("assert(false, 127); return end P; end M.");
  Only("L-3");

  (* P-9 *)
  Put("module M; (*@ purpose: x`old o: x + 1`modifies: -`*) procedure P(x: integer); ");
  Add("var o: integer; begin end P; end M.");
  Only("P-9");
  Put("module M; (*@ purpose: x`old o: x + 1`modifies: -`*) procedure P(x: integer); ");
  Add("var o: integer; begin o := x + 2 end P; end M.");
  Only("P-9");
  Put("module M; (*@ purpose: x`old o: x + 1`modifies: -`*) procedure P(x: integer); ");
  Add("begin o := x + 1 end P; end M.");
  Only("P-9");
  Put("module M; (*@ purpose: x`old o: x + 1`modifies: -`*) procedure P(x: integer); ");
  Add("var o: integer; begin o := (x +`1) end P; end M.");
  Clean;
  Put("module M; (*@ purpose: x`old o:`modifies: -`*) procedure P(x: integer); ");
  Add("var o: integer; begin o := x end P; end M.");
  Clean;

  (* P-11, L-3 *)
  Put("module M; (*@ purpose: x`modifies: -`*) procedure F(): integer; begin end F; ");
  Add("end M.");
  Only("P-11");
  Put("module M; (*@ purpose: x`modifies: -`*) procedure F*(): integer; begin return ");
  Add("1 end F; end M.");
  Only("P-11");
  Put("module M; (*@ purpose: x`post 60: result = 1`modifies: -`*) procedure F(): ");
  Add("integer; var result: integer; begin result := 1; assert(result = 1, 60); ");
  Add("return 1 end F; end M.");
  Only("P-11");
  Put("module M; (*@ purpose: x`modifies: -`*) procedure F(x: integer): integer; ");
  Add("begin if x = 0 then return 1 end; return 2 end F; end M.");
  Only("L-3");
  Put("module M; (*@ purpose: x`modifies: -`*) procedure P; begin return end P; end ");
  Add("M.");
  Only("L-3");

  Out.String("LintFrameTest: OK"); Out.Ln
end LintFrameTest.
