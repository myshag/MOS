(*@ module: CheckSystem
    kind: lib
    purpose: Проверка клауз symbol и interrupt (Y-2, Y-4, docs/KERNEL.md). Symbol есть только у
      процедур модуля вида system, называет функцию из RtSym, и сигнатура процедуры совпадает с
      сигнатурой функции (integer -- i, longint -- l и p, без результата -- v; параметры --
      значения). Interrupt -- тоже только в модуле system, без symbol; процедура без результата
      с параметрами-значениями longint: () или (frame) или (frame, code).
*)
module CheckSystem;

import Ast, CheckCtx, ModKind, RtSym, Sem, Symbols, Types;

(*@ purpose: Тип t соответствует знаку сигнатуры ch.
    pre 20: c # nil
    modifies: -
    example: Fits(c, Types.TLong, "p") -- истина
*)
procedure Fits(c: CheckCtx.Ctx; t: integer; ch: char): boolean;
  var result: boolean;
begin
  assert(c # nil, 20);
  if ch = "v" then result := t = Types.NoType
  elsif (t < 1) or (t >= Types.Count(c.types)) then result := false
  elsif ch = "i" then result := Types.Kind(c.types, t) = Types.TInt
  else result := Types.Kind(c.types, t) = Types.TLong
  end;
  return result
end Fits;

(*@ purpose: Сигнатура процедуры p совпадает с сигнатурой функции номер i из RtSym.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NProcDecl)
    pre 22: (i >= 0) & (i < RtSym.Count)
    modifies: -
    example: procedure New(n: longint): longint и okc_new ("p:l") -- истина
*)
procedure Same(c: CheckCtx.Ctx; p, i: integer): boolean;
  var result: boolean; sig, k, m: integer; s: array RtSym.NameLen of char;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NProcDecl), 21);
  assert((i >= 0) & (i < RtSym.Count), 22);
  RtSym.Sig(i, s); sig := Sem.TypeOf(c.sem, p);
  result := (sig >= 1) & (sig < Types.Count(c.types));
  if result then
    m := Types.MemberCount(c.types, sig);
    result := (Types.Kind(c.types, sig) = Types.KProc) & Fits(c, Types.Base(c.types, sig), s[0])
      & (m + 2 < len(s)) & (s[m + 2] = 0X)
  end;
  k := 0;
  (*@ invariant -: параметры до k соответствуют сигнатуре s
      variant: Types.MemberCount(c.types, sig) - k
  *)
  while result & (k < Types.MemberCount(c.types, sig)) do
    result := (Types.MemberFlag(c.types, sig, k) = 0)
      & Fits(c, Types.MemberType(c.types, sig, k), s[k + 2]);
    inc(k)
  end;
  return result
end Same;

(*@ purpose: Сигнатура процедуры p годится для обработчика прерывания (Y-4): без результата,
      не больше двух параметров-значений типа longint.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NProcDecl)
    modifies: -
    example: procedure Fault(frame, code: longint) -- истина
*)
procedure Handler(c: CheckCtx.Ctx; p: integer): boolean;
  var result: boolean; sig, k: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, p) & (Ast.Kind(c.tree, p) = Ast.NProcDecl), 21);
  sig := Sem.TypeOf(c.sem, p);
  result := (sig >= 1) & (sig < Types.Count(c.types));
  if result then
    result := (Types.Kind(c.types, sig) = Types.KProc) & (Types.Base(c.types, sig) = Types.NoType)
      & (Types.MemberCount(c.types, sig) <= 2)
  end;
  k := 0;
  (*@ invariant -: параметры до k -- значения longint
      variant: Types.MemberCount(c.types, sig) - k
  *)
  while result & (k < Types.MemberCount(c.types, sig)) do
    result := (Types.MemberFlag(c.types, sig, k) = 0)
      & Fits(c, Types.MemberType(c.types, sig, k), "l");
    inc(k)
  end;
  return result
end Handler;

(*@ purpose: Отметить объект o процедуры d списка описаний first как обработчик прерывания,
      если у неё есть клауза interrupt (Y-4); по отметке проверяют Machine.ProcAdr (Y-5).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, d) & (Ast.Kind(c.tree, d) = Ast.NProcDecl)
    pre 22: (o >= 1) & (o < Symbols.ObjCount(c.syms))
    modifies: c.syms^
    example: Mark(c, d, first, o) для procedure Tick с interrupt: IRQ 0
*)
procedure Mark*(c: CheckCtx.Ctx; d, first, o: integer);
  var f: longint;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, d) & (Ast.Kind(c.tree, d) = Ast.NProcDecl), 21);
  assert((o >= 1) & (o < Symbols.ObjCount(c.syms)), 22);
  f := Symbols.Get(c.syms, o, Symbols.FFlags);
  if ModKind.Interrupt(c.tree, first, d) & (f div Symbols.Interrupt mod 2 = 0) then
    Symbols.Set(c.syms, o, Symbols.FFlags, f + Symbols.Interrupt)
  end
end Mark;

(*@ purpose: Проверить клаузы symbol и interrupt процедур модуля root (Y-2, Y-4).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule)
    modifies: c.diag^
    example: symbol: okc_new у процедуры модуля io даёт ошибку Y-2
*)
procedure Module*(c: CheckCtx.Ctx; root: integer);
  var n, prev, i: integer; system: boolean; name: array RtSym.NameLen of char;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, root) & (Ast.Kind(c.tree, root) = Ast.NModule), 21);
  system := ModKind.IsSystem(c.tree, root);
  prev := Ast.NoNode; n := Ast.Child(c.tree, root, 1);
  (*@ invariant -: процедуры до n проверены
      variant: root - n
  *)
  while (n # Ast.NoNode) & (n < root) do
    if (Ast.Kind(c.tree, n) = Ast.NProcDecl) & (prev # Ast.NoNode)
        & ModKind.Symbol(c.tree, prev, n, name) then
      i := RtSym.Find(name);
      if ~system then CheckCtx.Fail(c, n, "Y-2: symbol clause outside a system module")
      elsif i = RtSym.NoSym then CheckCtx.Fail(c, n, "Y-2: unknown symbol")
      elsif ~Same(c, n, i) then CheckCtx.Fail(c, n, "Y-2: signature does not match the symbol")
      end
    end;
    if (Ast.Kind(c.tree, n) = Ast.NProcDecl) & (prev # Ast.NoNode)
        & ModKind.Interrupt(c.tree, prev, n) then
      if ~system then CheckCtx.Fail(c, n, "Y-4: interrupt clause outside a system module")
      elsif ModKind.Symbol(c.tree, prev, n, name) then
        CheckCtx.Fail(c, n, "Y-4: interrupt procedure with a symbol clause")
      elsif ~Handler(c, n) then
        CheckCtx.Fail(c, n, "Y-4: wrong signature of an interrupt procedure")
      end
    end;
    prev := n; n := Ast.Next(c.tree, n)
  end
end Module;

end CheckSystem.
