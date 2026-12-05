(*@ module: SemaTest
    kind: test
    purpose: Тесты контракта Sema и Unit: стандартные интерфейсы, порядок импорта, циклы.
*)
module SemaTest;

import Diag, Out, Sema, StdText, Strings, Unit;

var
  bad: integer;
  buf: array 1024 of char;

(*@ purpose: Дописать text в buf через пробел.
    modifies: buf
*)
procedure Add(text: array of char);
begin
  Strings.Append(" ", buf); Strings.Append(text, buf)
end Add;

(*@ purpose: Проверить, что список d содержит ровно errs ошибок и первая из них -- msg.
    modifies: bad, io
*)
procedure Expect(name: array of char; d: Diag.List; errs: integer; msg: array of char);
  var m: array Diag.MaxText of char;
begin
  m[0] := 0X;
  if Diag.Count(d) >= 1 then Diag.GetText(d, 0, m) end;
  if (Diag.Errors(d) # errs) or (errs > 0) & (m # msg) then
    Out.String(name); Out.String(" -> "); Out.Int(Diag.Errors(d), 0); Out.String(" ");
    Out.String(m); Out.Ln; inc(bad)
  end
end Expect;

(*@ purpose: Стандартные интерфейсы проверяются без ошибок.
    modifies: bad, io
*)
procedure Std;
  var s: Sema.Sema; k: integer; m: array Diag.MaxText of char;
begin
  s := Sema.New();
  Sema.Run(s);
  if Sema.StdErrors(s) # 0 then
    Out.String("std errors: "); Out.Int(Sema.StdErrors(s), 0); Out.Ln; inc(bad);
    for k := 0 to 4 do
      m[0] := 0X; Sema.StdDiag(s, k, m); Out.String(m); Out.Ln
    end
  end
end Std;

(*@ purpose: Модуль, импортирующий все стандартные модули, и обращения к ним.
    modifies: bad, io
*)
procedure UseStd;
  var s: Sema.Sema; d, e: Diag.List;
begin
  s := Sema.New(); d := Diag.New(); e := Diag.New();
  copy("module A; import Out, Err, In, Strings, Files, Math, MathL, Conv, Bit, Args,", buf);
  Add("Random, Timer; var i: integer; x: real; y: longreal; f: Files.File; t: array 8 of char;");
  Add("begin Out.Int(Args.argc, 0); Out.Ln; Err.String('e'); In.Int(i);");
  Add("if In.Done then i := Strings.Length(t) end; f := Files.Open('a', 'r'); Files.Close(f);");
  Add("x := Math.Sqrt(x); y := MathL.Sin(y); i := Conv.IntVal(t); i := Bit.And(i, 1);");
  Add("Args.GetArg(0, t); i := Random.Roll(6); i := Timer.Now(); f := Files.stdout end A.");
  Sema.Add(s, buf, d);
  Sema.Add(s, "module B; import Args; begin Args.argc := 1 end B.", e);
  Sema.Run(s);
  Expect("A", d, 0, "");
  Expect("B", e, 1, "variable expected")
end UseStd;

(*@ purpose: Порядок импорта, цикл, модуль с ошибкой разбора, неизвестный модуль.
    modifies: bad, io
*)
procedure Order;
  var s: Sema.Sema; a, b, c, d, e, f, g: Diag.List;
begin
  s := Sema.New();
  a := Diag.New(); b := Diag.New(); c := Diag.New(); d := Diag.New(); e := Diag.New();
  f := Diag.New(); g := Diag.New();
  Sema.Add(s, "module B; import A; var x: integer; begin x := A.K; A.P end B.", b);
  Sema.Add(s, "module A; const K* = 1; procedure P*; begin end P; end A.", a);
  Sema.Add(s, "module C; import D; end C.", c);
  Sema.Add(s, "module D; import C; end D.", d);
  Sema.Add(s, "module E; begin end", e);
  Sema.Add(s, "module F; import E; begin x := 1 end F.", f);
  Sema.Add(s, "module G; import Nope; end G.", g);
  assert(Sema.CanAdd(s));
  Sema.Run(s);
  Expect("A", a, 0, ""); Expect("B", b, 0, "");
  Expect("C", c, 1, "cyclic import"); Expect("D", d, 1, "cyclic import");
  Expect("E", e, 0, ""); Expect("F", f, 0, "");
  Expect("G", g, 1, "unknown module")
end Order;

(*@ purpose: Модуль программы с именем стандартного заменяет его интерфейс; второй такой
      модуль -- обычная единица (повтор имени).
    modifies: bad, io
*)
procedure Own;
  var s: Sema.Sema; a, b: Diag.List; k, n: integer;
begin
  s := Sema.New(); a := Diag.New(); b := Diag.New();
  Sema.Add(s, "module A; import Strings; var i: integer; begin i := Strings.Twice(2) end A.", a);
  buf[0] := 0X;
  Add("module Strings; procedure Twice*(x: integer): integer;");
  Add("begin return 2 * x end Twice; end Strings.");
  Sema.Add(s, buf, b);
  Sema.Run(s);
  Expect("A own", a, 0, ""); Expect("Strings own", b, 0, "");
  assert(Sema.StdErrors(s) = 0);
  n := 0;
  for k := 0 to Sema.OrderCount(s) - 1 do
    if ~Sema.IsStd(s, k) then inc(n) end
  end;
  if n # 2 then Out.String("own units: "); Out.Int(n, 0); Out.Ln; inc(bad) end
end Own;

(*@ purpose: Имя и импорт разобранной единицы.
    modifies: bad, io
*)
procedure Units;
  var u: Unit.Unit; s: array 16 of char;
begin
  u := Unit.Parse("module M; import Out, Strings; end M.");
  if Unit.Failed(u) then Out.String("parse failed"); Out.Ln; inc(bad)
  else
    Unit.GetName(u, s); assert(s = "M");
    assert(Unit.ImportCount(u) = 2);
    Unit.GetImport(u, 1, s);
    if s # "Strings" then Out.String("import 1: "); Out.String(s); Out.Ln; inc(bad) end
  end;
  assert(Unit.Failed(Unit.Parse("module")));
  assert(StdText.Count = 13)
end Units;

(*@ purpose: Machine.ProcAdr (Y-5): адрес входа берётся только у обработчика прерывания
      этого модуля (знак ` в тексте -- перевод строки).
    modifies: bad, buf, io
*)
procedure Handlers;
  var s: Sema.Sema; d, e, f: Diag.List; k: integer;
begin
  s := Sema.New(); d := Diag.New(); e := Diag.New(); f := Diag.New();
  copy("(*@ module: K`kind: system`purpose: x`*) module K; import Machine; var a: longint;", buf);
  Add("(*@ purpose: x`interrupt: x`*) procedure T*; begin end T;");
  Add("(*@ purpose: x`interrupt: x`*) procedure E(frame, code: longint); begin end E;");
  Add("(*@ purpose: x`*) procedure P; begin end P;");
  Add("begin a := Machine.ProcAdr(T) + Machine.ProcAdr(E) + Machine.ProcAdr(P) end K.");
  for k := 0 to Strings.Length(buf) - 1 do if buf[k] = "`" then buf[k] := 0AX end end;
  Sema.Add(s, buf, d);
  copy("(*@ module: L`kind: system`purpose: x`*) module L; import Machine; var a: longint;", buf);
  Add("(*@ purpose: x`*) procedure P(var x: integer); begin end P;");
  Add("begin a := Machine.ProcAdr(P) end L.");
  for k := 0 to Strings.Length(buf) - 1 do if buf[k] = "`" then buf[k] := 0AX end end;
  Sema.Add(s, buf, e);
  copy("(*@ module: N`kind: system`purpose: x`*) module N; import K, Machine;", buf);
  Add("var a: longint;");
  Add("begin a := Machine.ProcAdr(K.T) end N.");
  for k := 0 to Strings.Length(buf) - 1 do if buf[k] = "`" then buf[k] := 0AX end end;
  Sema.Add(s, buf, f);
  Sema.Run(s);
  Expect("K", d, 0, "");
  Expect("L", e, 1,
    "Y-5: ProcAdr expects an interrupt or integer-parameter procedure of this module");
  Expect("N", f, 1,
    "Y-5: ProcAdr expects an interrupt or integer-parameter procedure of this module")
end Handlers;

begin
  bad := 0;
  Std; UseStd; Order; Own; Units; Handlers;
  if bad = 0 then Out.String("SemaTest: ok") else Out.String("SemaTest: FAILED") end;
  Out.Ln
end SemaTest.
