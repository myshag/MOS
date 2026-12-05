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
  buf, lib, lin, ch, src: array 2048 of char;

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
  var t: Ast.Tree; p: PState.Parser; root, i: integer;
begin
  copy(text, src);
  for i := 0 to Strings.Length(src) - 1 do
    if src[i] = "`" then src[i] := 0AX end
  end;
  d := Diag.New();
  t := Ast.New();
  p := PState.New(src, t, d);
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

(*@ purpose: Начать модуль с контрактом P: общее начало ch и текст text.
    modifies: state
*)
procedure Chan(text: array of char);
begin
  copy(ch, buf); Add(text)
end Chan;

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
  (* контракты и концы каналов (PROCESSES.md, раздел 4) *)
  copy("module M; type Req = linear pointer to ReqDesc; ReqDesc = record k: integer end;", ch);
  Strings.Append(" Rep = linear pointer to RepDesc; RepDesc = record v: integer end;", ch);
  Strings.Append(" P = contract client Req; server Rep; rest Ready: Req -> Busy;", ch);
  Strings.Append(" Busy: Rep -> Ready end;", ch);
  Chan("C = client of P; Box = linear pointer to BoxDesc; BoxDesc = record s: server of P end;");
  LinOk("var c, d: C; s: server of P; b: Box; begin c := nil; if c = nil then end end M.");
  Chan("Q = contract client Req; server Req; R: Req -> R end; end M.");
  LinBad("message is listed twice");
  Chan("Q = contract client Req, ReqDesc; R: Req -> R end; end M.");
  LinBad("message must be a linear pointer type");
  Chan("Q = contract client Req; R: Rep -> R end; end M.");
  LinBad("message is not in the contract");
  Chan("Q = contract client Req; R: Req -> S end; end M.");
  LinBad("unknown state");
  Chan("Q = contract client Req; server Rep; R: Req -> R, Rep -> R end; end M.");
  LinBad("both sides send in one state");
  Chan("Q = contract client Req; server Rep; rest R: Rep -> R end; end M.");
  LinBad("server sends in a rest state");
  Chan("Q = contract client Req; R: Req -> R, Req -> R end; end M.");
  LinBad("message repeats in a state");
  Chan("Q = contract client Req; R: Req -> R; R: Req -> R end; end M.");
  LinBad("state is declared twice");
  Chan("var x: P; end M.");
  LinBad("contract is not a type of values");
  Chan("var x: contract client Req; R: Req -> R end; end M.");
  LinBad("contract types must be named");
  Chan("E = client of Req; end M.");
  LinBad("contract expected");
  Chan("var c: client of P; s: server of P; begin if c = s then end end M.");
  LinBad("operands of wrong type");
  Chan("var c: client of P; d: client of P; begin if c = d then end end M.");
  LinBad("operands of wrong type");
  Chan("procedure Server(s: server of P); var q: Req; r: Rep;");
  Lin("begin while receive(s, q) do new(r); r.v := q.k; dispose(q); send(s, r) end;");
  Lin("dispose(q); dispose(s) end Server;");
  Lin("procedure Client; var c: client of P; s: server of P; q: Req; r: Rep; ok: boolean;");
  Lin("begin channel(c, s); spawn Server(s); new(q); send(c, q);");
  Lin("if receive(c, r) then r.v := 0 end; dispose(r);");
  Lin("select | receive(c, r): dispose(r) | closed(c): ok := true else ok := false end;");
  Lin("dispose(r); dispose(c) end Client;");
  Lin("procedure Named; var c: client of P; s: server of P;");
  Lin("begin if connect(c, 'store') & accept(s, 'store') then end;");
  LinOk("dispose(c); dispose(s) end Named; end M.");
  Chan("procedure X(c: client of P); var r: Rep; begin send(c, r); dispose(c) end X; end M.");
  LinBad("message is not sent by this side");
  Chan("procedure X(c: client of P); var q: Req; ok: boolean;");
  Lin("begin ok := receive(c, q); dispose(q); dispose(c) end X; end M.");
  LinBad("message is not received by this side");
  Chan("procedure X; var c: client of P; s: server of P; begin channel(c, c) end X; end M.");
  LinBad("server end expected");
  Chan("procedure X(x: integer); var q: Req; begin new(q); send(x, q) end X; end M.");
  LinBad("channel end expected");
  Chan("procedure X; var c: client of P; begin if connect(c, 5) then end end X; end M.");
  LinBad("string expected");
  Chan("procedure X; var c: client of P; begin if accept(c, 'a') then end end X; end M.");
  LinBad("server end expected");
  Chan("procedure F(): integer; begin return 1 end F; begin spawn F() end M.");
  LinBad("task procedure must not return a result");
  Chan("procedure T(var x: integer); begin end T; var y: integer; begin spawn T(y) end M.");
  LinBad("task parameters must be scalar values");
  Chan("procedure T(s: array of char); begin end T; begin spawn T('ab') end M.");
  LinBad("task parameters must be scalar values");
  Chan("procedure T(c: server of P; x: real; b: boolean); begin dispose(c) end T;");
  Lin("var c: client of P; s: server of P; begin channel(c, s); spawn T(s, 1.0, true);");
  LinOk(" dispose(c) end M.");
  Chan("var t: procedure; begin spawn t() end M.");
  LinBad("procedure name expected");
  Chan("procedure X(c: client of P; q: Req);");
  Lin("begin select | send(c, q): else end; dispose(c) end X; end M.");
  LinBad("receive or closed expected");
  Chan("procedure X(c: client of P); var r: Rep;");
  Lin("begin new(r); if receive(c, r) then end; dispose(r); dispose(c) end X; end M.");
  LinBad("linear variable is not empty");
  Chan("procedure X(c: client of P); begin end X; end M.");
  LinBad("linear variable may own an object at the end");
  Chan("procedure X(c: client of P); var r: Rep;");
  Lin("begin select | receive(c, r): | closed(c): dispose(c) else end; dispose(r) end X; end M.");
  LinBad("linear variable may own an object at the end");

  (* V-1: интерфейс сервиса -- значения копией *)
  Put("(*@ module: S`kind: service`purpose: x`*) module S; type K* = array 8 of char; ");
  Add("R* = record k: K; n: integer end; T = pointer to R; ");
  Add("procedure P*(k: K; var r: R; var err: integer); begin end P; ");
  Add("procedure F*(x: real; var err: integer): boolean; begin return true end F; ");
  Add("procedure Q(p: T); begin end Q; end S.");
  Ok(buf);
  Bad("(*@ module: S`kind: service`purpose: x`*) module S; var x*: integer; end S.",
    "V-1: service exports a variable");
  Put("(*@ module: S`kind: service`purpose: x`*) module S; ");
  Add("procedure P*(s: array of char); begin end P; end S.");
  Bad(buf, "V-1: service parameter cannot be passed by copy");
  Put("(*@ module: S`kind: service`purpose: x`*) module S; type T = pointer to R; ");
  Add("R = record end; procedure P*(var t: T); begin end P; end S.");
  Bad(buf, "V-1: service parameter cannot be passed by copy");
  Put("(*@ module: S`kind: service`purpose: x`*) module S; type T = pointer to R; ");
  Add("R = record end; procedure P*(): T; begin return nil end P; end S.");
  Bad(buf, "V-1: service procedure result cannot be passed by copy");
  Ok("(*@ module: S`kind: lib`purpose: x`*) module S; var x*: integer; end S.");
  (* D-1: манифест экспортирует Build(d: Deploy.Plan); Build с Deploy -- xtest/deploy *)
  Bad("(*@ module: D`kind: deploy`purpose: x`*) module D; end D.",
    "D-1: deploy module has no procedure Build*(d: Deploy.Plan)");
  Put("(*@ module: D`kind: deploy`purpose: x`*) module D; ");
  Add("procedure Build*(d: integer); begin end Build; end D.");
  Bad(buf, "D-1: deploy module has no procedure Build*(d: Deploy.Plan)");
  (* Y-2: клауза symbol -- в модуле system, имя из RtSym, та же сигнатура *)
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`symbol: okc_halt`*) procedure H(c: integer); begin end H; ");
  Add("(*@ purpose: x`symbol: okc_new`*) procedure N(n: longint): longint; ");
  Add("begin return n end N; end K.");
  Ok(buf);
  Put("(*@ module: K`kind: io`purpose: x`*) module K; ");
  Add("(*@ purpose: x`symbol: okc_halt`*) procedure H(c: integer); begin end H; end K.");
  Bad(buf, "Y-2: symbol clause outside a system module");
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`symbol: printf`*) procedure H(c: integer); begin end H; end K.");
  Bad(buf, "Y-2: unknown symbol");
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`symbol: okc_halt`*) procedure H(c: longint); begin end H; end K.");
  Bad(buf, "Y-2: signature does not match the symbol");
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`symbol: okc_halt`*) procedure H(var c: integer); begin end H; end K.");
  Bad(buf, "Y-2: signature does not match the symbol");
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`symbol: okc_dispose`*) procedure D(p: longint): longint; ");
  Add("begin return p end D; end K.");
  Bad(buf, "Y-2: signature does not match the symbol");
  (* Y-4: клауза interrupt -- в модуле system, без symbol, () или (frame) или (frame, code) *)
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`interrupt: IRQ 0`*) procedure T; begin end T; ");
  Add("(*@ purpose: x`interrupt: x`*) procedure F(frame: longint); begin end F; ");
  Add("(*@ purpose: x`interrupt: x`*) procedure E(frame, code: longint); begin end E; ");
  Add("begin T; E(1, 2) end K.");
  Ok(buf);
  Put("(*@ module: K`kind: io`purpose: x`*) module K; ");
  Add("(*@ purpose: x`interrupt: x`*) procedure T; begin end T; end K.");
  Bad(buf, "Y-4: interrupt clause outside a system module");
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`interrupt: x`symbol: okc_halt`*) procedure T(c: integer); ");
  Add("begin end T; end K.");
  Bad(buf, "Y-4: interrupt procedure with a symbol clause");
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`interrupt: x`*) procedure T(c: integer); begin end T; end K.");
  Bad(buf, "Y-4: wrong signature of an interrupt procedure");
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`interrupt: x`*) procedure T(var c: longint); begin end T; end K.");
  Bad(buf, "Y-4: wrong signature of an interrupt procedure");
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`interrupt: x`*) procedure T(a, b, c: longint); begin end T; end K.");
  Bad(buf, "Y-4: wrong signature of an interrupt procedure");
  Put("(*@ module: K`kind: system`purpose: x`*) module K; ");
  Add("(*@ purpose: x`interrupt: x`*) procedure T(): boolean; begin return true end T; end K.");
  Bad(buf, "Y-4: wrong signature of an interrupt procedure");
  assert(bad = 0);
  Out.String("CheckDeclTest: OK"); Out.Ln
end CheckDeclTest.
