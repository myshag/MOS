(*@ module: CheckDeclTest
    kind: test
    purpose: Тесты контракта CheckDecl (и CheckData, CheckTypeDecl, CheckProcDecl, CheckBody).
*)
module CheckDeclTest;

import Ast, CheckCtx, CheckDecl, Diag, Names, Out, ParseDecl, Predef, PState, Strings, Symbols,
  Types;

var
  n: Names.Table;
  ty: Types.Table;
  sy: Symbols.Table;
  d: Diag.List;
  c: CheckCtx.Ctx;
  reg, bad: integer;
  buf, lib, lin: array 2048 of char;

(*@ purpose: Начать текст в buf.
    modifies: buf
*)
procedure Put(text: array of char);
begin
  copy(text, buf)
end Put;

(*@ purpose: Дописать text в buf через пробел.
    modifies: buf
*)
procedure Add(text: array of char);
begin
  Strings.Append(" ", buf); Strings.Append(text, buf)
end Add;

(*@ purpose: Разобрать и проверить модуль text в общих таблицах с реестром reg.
    modifies: state
*)
procedure Check(text: array of char);
  var t: Ast.Tree; p: PState.Parser; root: integer;
begin
  d := Diag.New();
  t := Ast.New();
  p := PState.New(text, t, d);
  root := ParseDecl.Module(p);
  if PState.Failed(p) then Out.String("parse: "); Out.String(text); Out.Ln end;
  assert(~PState.Failed(p));
  c := CheckCtx.New(t, d, n, ty, sy);
  CheckDecl.Module(c, root, reg)
end Check;

(*@ purpose: Новые таблицы с проверенным модулем Lib в реестре.
    modifies: state
*)
procedure Fresh;
begin
  n := Names.New(); ty := Types.New(); sy := Symbols.New();
  Predef.Install(n, sy);
  reg := Symbols.NewScope(sy, Symbols.Universe);
  Check(lib);
  assert(Diag.Errors(d) = 0)
end Fresh;

(*@ purpose: Проверить, что модуль text проходит без ошибок; иначе печать и bad + 1.
    modifies: state
*)
procedure Ok(text: array of char);
  var m: array Diag.MaxText of char;
begin
  Fresh;
  Check(text);
  if Diag.Errors(d) # 0 then
    Diag.GetText(d, 0, m);
    Out.String(text); Out.String(" -> "); Out.String(m); Out.Ln; inc(bad)
  end
end Ok;

(*@ purpose: Проверить, что модуль text даёт ровно одну ошибку с текстом msg.
    modifies: state
*)
procedure Bad(text, msg: array of char);
  var m: array Diag.MaxText of char;
begin
  Fresh;
  Check(text);
  m[0] := 0X;
  if Diag.Total(d) >= 1 then Diag.GetText(d, 0, m) end;
  if (Diag.Errors(d) # 1) or (m # msg) then
    Out.String(text); Out.String(" -> "); Out.Int(Diag.Errors(d), 0); Out.String(" ");
    Out.String(m); Out.Ln; inc(bad)
  end
end Bad;

(*@ purpose: Начать модуль проверки владения: общее начало lin и текст text.
    modifies: state
*)
procedure Linear(text: array of char);
begin
  copy(lin, buf); Add(text)
end Linear;

(*@ purpose: Продолжить модуль проверки владения текстом text.
    modifies: state
*)
procedure Lin(text: array of char);
begin
  Add(text)
end Lin;

(*@ purpose: Закончить модуль проверки владения текстом text; ошибок нет.
    modifies: state
*)
procedure LinOk(text: array of char);
begin
  Add(text); Ok(buf)
end LinOk;

(*@ purpose: Модуль проверки владения даёт одну ошибку msg.
    modifies: state
*)
procedure LinBad(msg: array of char);
begin
  Bad(buf, msg)
end LinBad;

begin
  bad := 0;
  Put("module Lib; const Max* = 10; Hidden = 1; Name* = 'abc';");
  Add("type T* = integer; Node* = pointer to NodeDesc;");
  Add("NodeDesc* = record val*: integer; next*: Node; hid: integer end;");
  Add("procedure Put*(x: integer); begin end Put;");
  Add("procedure Get*(): integer; begin return 1 end Get; end Lib.");
  copy(buf, lib);
  (* правильные модули *)
  (* экспорт полей, неизвестный модуль, знаковая константа как строка *)
  Put("module M; import Lib; var p: Lib.Node; begin new(p); p.hid := 1 end M.");
  Bad(buf, "field is not exported");
  Put("module M; type R = record h: integer end; var r: R; begin r.h := 1 end M.");
  Ok(buf);
  Bad("module M; import Nope; var x: integer; begin Nope.P; x := Nope.K end M.", "unknown module");
  Put("module M; procedure P(s: array of char); begin end P;");
  Add("const C = 0AX; begin P(0DX); P(C); P('a') end M.");
  Ok(buf);
  Put("module M; procedure P(s: array of char); begin end P;");
  Add("var ch: char; begin P(ch) end M.");
  Bad(buf, "argument does not match the parameter");
  Ok("module M; end M.");
  Ok("module M; import Lib; var x: integer; begin x := Lib.Max; Lib.Put(x); x := Lib.Get() end M.");
  Ok("module M; import Lib; var s: array 8 of char; begin copy(Lib.Name, s) end M.");
  Put("module M; import Lib; var p: Lib.Node; v: Lib.T;");
  Add("begin new(p); p.next := nil; v := p.val end M.");
  Ok(buf);
  Put("module M; const A = 2; B = A * 3; S = 'xy'; R = 1.5; C = 'c'; Neg = -R; S2 = S;");
  Add("var a: array B of char; begin a[0] := C; a := S end M.");
  Ok(buf);
  Put("module M; type List = pointer to Node; Node = record v: integer; next: List end;");
  Add("Pair = record a, b: Node end; Arr = array 4 of Pair;");
  Add("Cmp = procedure (a, b: integer): boolean;");
  Add("var l: List; begin new(l); l.next := l; l.next.v := 1 end M.");
  Ok(buf);
  Put("module M; type Vec = pointer to array of integer; var v: Vec;");
  Add("begin new(v, 10); v[0] := 1 end M.");
  Ok(buf);
  Put("module M; procedure F(x: integer; var y: integer): integer; const K = 1; var z: integer;");
  Add("begin z := x + K; y := z; return z end F; var q: integer; begin q := F(1, q) end M.");
  Ok(buf);
  Put("module M; procedure ^ Odd(n: integer): boolean;");
  Add("procedure Even(n: integer): boolean; var r: boolean;");
  Add("begin if n = 0 then r := true else r := Odd(n - 1) end; return r end Even;");
  Add("procedure Odd(n: integer): boolean; var r: boolean;");
  Add("begin if n = 0 then r := false else r := Even(n - 1) end; return r end Odd;");
  Add("end M.");
  Ok(buf);
  Put("module M; procedure P(a: array of char; var b: array of integer); var i: integer;");
  Add("begin i := len(a); b[0] := i end P; end M.");
  Ok(buf);
  Put("module M; procedure Rec(n: integer): integer; var r: integer;");
  Add("begin r := 0; if n > 0 then r := Rec(n - 1) end; return r end Rec; end M.");
  Ok(buf);
  (* линейные указатели (PROCESSES.md, раздел 3) *)
  Put("module M; type Line = linear pointer to LineDesc;");
  Add("LineDesc = record len: integer; text: array 8 of char; next: Line end;");
  Add("Bytes = linear pointer to array of char; Box = record l: Line end;");
  Add("var l: Line; b: Bytes; x: integer;");
  Add("begin new(l); x := l.len; if l # nil then dispose(l) end; new(b, 4); dispose(b) end M.");
  Ok(buf);
  Put("module M; type P = pointer to R; R = record x: integer end;");
  Add("L = linear pointer to LD; LD = record p: P end; end M.");
  Bad(buf, "linear pointer base must be transferable");
  Put("module M; type L = linear pointer to LD; LD = record x: integer end;");
  Add("P = pointer to R; R = record l: L end; end M.");
  Bad(buf, "linear type under an ordinary pointer");
  Put("module M; type L = linear pointer to LD; LD = record f: procedure end; end M.");
  Bad(buf, "linear pointer base must be transferable");
  Put("module M; type P = pointer to R; R = record x: integer end; var p: P;");
  Add("begin new(p); dispose(p) end M.");
  Bad(buf, "linear pointer expected");
  Put("module M; type L = linear pointer to LD; LD = record x: integer end; var a, b: L;");
  Add("c: boolean; begin c := a = b end M.");
  Bad(buf, "operands of wrong type");
  Put("module M; type L = linear pointer to LD; LD = record x: integer end;");
  Add("Box = record l: L end; var a, b: Box; begin a := b end M.");
  Bad(buf, "incompatible assignment");
  Put("module M; type L = linear pointer to LD; LD = record x: integer end;");
  Add("Box = record l: L end; procedure P(b: Box); begin end P; var a: Box; begin P(a) end M.");
  Bad(buf, "argument does not match the parameter");


  (* импорт *)
  Bad("module M; import Nope; end M.", "unknown module");
  Bad("module M; import Lib, Lib; end M.", "duplicate declaration");
  Bad("module M; import Lib; var x: integer; begin x := Lib.Hidden end M.",
    "name is not exported by the module");
  Bad("module Lib; end Lib.", "duplicate module");
  (* константы *)
  Bad("module M; const A = 1; A = 2; end M.", "duplicate declaration");
  Bad("module M; var x: integer; const A = x; end M.", "constant expression expected");
  Bad("module M; const A = B; B = 1; end M.", "undeclared identifier");
  Bad("module M; const A = 1.5 * 2.0; end M.", "constant expression expected");
  Bad("module M; const A = 1 div 0; end M.", "division by zero");
  (* типы *)
  Bad("module M; type T = integer; T = char; end M.", "duplicate declaration");
  Bad("module M; type A = B; B = integer; end M.", "type is used before its declaration");
  Bad("module M; type R = record a: A end; A = array 2 of integer; end M.",
    "type is used before its declaration");
  Bad("module M; type R = record x: R end; end M.", "recursive record type");
  Bad("module M; type R = record x: array 2 of R end; end M.", "recursive record type");
  Bad("module M; type S = record r: integer end; R = record x: array 2 of S; y: R end; end M.",
    "recursive record type");
  Bad("module M; type A = array of integer; end M.", "open array in a type declaration");
  Bad("module M; type P = pointer to integer; end M.", "pointer base must be a record or an array");
  Bad("module M; type T = U; end M.", "undeclared identifier");
  (* переменные *)
  Bad("module M; var x: integer; x: char; end M.", "duplicate declaration");
  Bad("module M; var x: array of integer; end M.", "open array as a variable type");
  Bad("module M; var x: Undefined; end M.", "undeclared identifier");
  Bad("module M; var x: integer; begin x := 'abc' end M.", "incompatible assignment");
  (* процедуры *)
  Bad("module M; procedure P; end P; procedure P; end P; end M.", "duplicate declaration");
  Bad("module M; procedure ^ P(x: integer); procedure P(x: char); begin end P; end M.",
    "procedure differs from its forward declaration");
  Bad("module M; procedure ^ P; end M.", "forward procedure is not defined");
  Bad("module M; procedure P; begin Q end P; procedure Q; begin end Q; end M.",
    "undeclared identifier");
  Bad("module M; procedure P(x: integer); var x: char; begin end P; end M.",
    "duplicate declaration");
  Bad("module M; procedure P(x: integer); begin x := 'a' end P; end M.", "incompatible assignment");
  Bad("module M; procedure F(): integer; begin return 'a' end F; end M.",
    "incompatible return value");
  Bad("module M; procedure P; begin end P; begin return 1 end M.", "return outside a function");
  Bad("module M; procedure P(var x: integer); begin end P; begin P(1) end M.",
    "variable expected for a var parameter");
  Bad("module M; procedure P; var y: integer; begin end P; begin y := 1 end M.",
    "undeclared identifier");
  (* владение (PROCESSES.md, раздел 3.3) *)
  copy("module M; type Line = linear pointer to LineDesc; ", lin);
  Strings.Append("LineDesc = record len: integer; next: Line end; var g: Line; ", lin);
  Linear("procedure P(l: Line); begin dispose(l) end P;");
  Lin("procedure F(n: integer): Line; var result, node: Line; i: integer; begin result := nil;");
  Lin("for i := n to 1 by -1 do new(node); node.len := i;");
  Lin("node.next := result; result := node end;");
  Lin("return result end F;");
  Lin("procedure G(var l: Line); var k: Line; begin k := l; l := k end G;");
  Lin("procedure H(l: Line); begin if l # nil then g := l end; dispose(l) end H;");
  Lin("procedure Q(l: Line); var k: Line; begin k := l; P(k) end Q;");
  Lin("procedure R; var k: Line; begin G(k); dispose(k); while g = nil do new(k); P(k) end end R;");
  Lin("procedure S(l: Line): Line; var result: Line;");
  Lin("begin result := nil; case l.len of 1: result := l | 2: dispose(l) else P(l) end;");
  Lin("return result end S;");
  LinOk("begin new(g); P(g); g := F(3); dispose(g) end M.");
  Linear("procedure P(l: Line); begin end P; end M.");
  LinBad("linear variable may own an object at the end");
  Linear("procedure P(l: Line); var k: Line; begin new(k); k := l; dispose(k) end P; end M.");
  LinBad("linear variable is not empty");
  Linear("procedure P(l: Line); begin new(l); dispose(l) end P; end M.");
  LinBad("linear variable is not empty");
  Linear("procedure P(l: Line); begin if l.len > 0 then dispose(l) end end P; end M.");
  LinBad("linear variable may own an object at the end");
  Linear("procedure P; var k: Line; begin while g = nil do new(k) end; dispose(k) end P; end M.");
  LinBad("linear variable is not empty");
  Linear("procedure F(): Line; var result: Line; begin new(result); return result end F;");
  Lin("begin if F() # nil then end end M.");
  LinBad("linear result is lost");
  Linear("procedure P(var l: Line); var k: Line; begin P(k) end P; end M.");
  LinBad("linear variable may own an object at the end");
  assert(bad = 0);
  Out.String("CheckDeclTest: OK"); Out.Ln
end CheckDeclTest.
