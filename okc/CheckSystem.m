(*@ module: CheckSystem
    kind: lib
    purpose: Проверка клаузы symbol (Y-2, docs/KERNEL.md): она есть только у процедур модуля
      вида system, называет функцию из RtSym, и сигнатура процедуры совпадает с сигнатурой
      функции (integer -- i, longint -- l и p, без результата -- v; параметры -- значения).
*)
module CheckSystem;

import Ast, CheckCtx, ModKind, RtSym, Sem, Types;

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

(*@ purpose: Проверить клаузы symbol процедур модуля root (Y-2).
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
    prev := n; n := Ast.Next(c.tree, n)
  end
end Module;

end CheckSystem.
