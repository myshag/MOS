(*@ module: IrCall
    kind: lib
    purpose: Текст вызова процедуры в IR по уже вычисленным аргументам; заголовки функций.
    note: Аргумент -- скаляр (тип и значение), адрес (ptr) или длина открытой размерности (i64);
      их порядок и виды задаёт IrExpr по сигнатуре (docs/IR.md, раздел 4). Параметры и
      результаты i1 и i8 помечаются zeroext.
*)
module IrCall;

import Ast, IrCtx, IrLoc, IrShare, IrType, Symbols, Types;

const
  MaxArgs* = 256;    (* наибольшее число аргументов IR одного вызова *)
  KValue* = 0; KPtr* = 1; KLen* = 2;   (* виды аргументов *)

type
  Args* = record
    n*: integer;
    kind*, ty*, tmp*: array MaxArgs of integer
  end;

(*@ purpose: Пустой список аргументов.
    modifies: a
    example: после Clear(a) a.n = 0
*)
procedure Clear*(var a: Args);
begin
  a.n := 0
end Clear;

(*@ purpose: Добавить аргумент вида kind (тип ty для скаляра) со значением tmp.
    pre 20: (a.n >= 0) & (a.n < MaxArgs)
    pre 21: (kind >= KValue) & (kind <= KLen) & (tmp >= 1)
    post 60: a.n = oldN + 1
    old oldN: a.n
    modifies: a
    example: Add(a, KPtr, 0, t) -- адрес t
*)
procedure Add*(var a: Args; kind, ty, tmp: integer);
  var oldN: integer;
begin
  assert((a.n >= 0) & (a.n < MaxArgs), 20);
  assert((kind >= KValue) & (kind <= KLen) & (tmp >= 1), 21);
  oldN := a.n;
  a.kind[a.n] := kind; a.ty[a.n] := ty; a.tmp[a.n] := tmp; inc(a.n);
  assert(a.n = oldN + 1, 60)
end Add;

(*@ purpose: Дописать тип результата сигнатуры sig с атрибутом (zeroext i1) или void.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (sig >= 1) & (sig < Types.Count(g.c.types)) & (Types.Kind(g.c.types, sig) = Types.KProc)
    modifies: g.out^
    example: для функции с результатом boolean дописывает zeroext i1
*)
procedure Result*(g: IrCtx.Gen; sig: integer);
  var rt: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((sig >= 1) & (sig < Types.Count(g.c.types)) & (Types.Kind(g.c.types, sig) = Types.KProc),
    21);
  rt := Types.Base(g.c.types, sig);
  if rt = Types.NoType then IrCtx.S(g, "void")
  else
    if (Types.Kind(g.c.types, rt) = Types.TBool) or (Types.Kind(g.c.types, rt) = Types.TChar) then
      IrCtx.S(g, "zeroext ")
    end;
    IrCtx.V(g, rt)
  end
end Result;

(*@ purpose: Вызвать процедуру: прямо (объект o) или через значение-адрес fn (o = 0) с
      сигнатурой sig и аргументами a; результат -- временное значение функции или 0.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (sig >= 1) & (sig < Types.Count(g.c.types)) & (Types.Kind(g.c.types, sig) = Types.KProc)
    pre 22: (o >= 1) or (fn >= 1)
    post 60: (result = 0) = (Types.Base(g.c.types, sig) = Types.NoType)
    modifies: g^, g.out^
    example: вызов Out.Ln дописывает call void @"Out.Ln"()
*)
procedure Emit*(g: IrCtx.Gen; o, fn, sig: integer; var a: Args): integer;
  var result, k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((sig >= 1) & (sig < Types.Count(g.c.types)) & (Types.Kind(g.c.types, sig) = Types.KProc),
    21);
  assert((o >= 1) or (fn >= 1), 22);
  result := 0;
  if Types.Base(g.c.types, sig) = Types.NoType then IrCtx.Ins(g, "")
  else result := IrCtx.Temp(g); IrCtx.Def(g, result)
  end;
  IrCtx.S(g, "call "); Result(g, sig); IrCtx.S(g, " ");
  if o >= 1 then IrLoc.Global(g, o) else IrCtx.T(g, fn) end;
  IrCtx.S(g, "(");
  for k := 0 to a.n - 1 do
    if k > 0 then IrCtx.S(g, ", ") end;
    if a.kind[k] = KPtr then IrCtx.S(g, "ptr ")
    elsif a.kind[k] = KLen then IrCtx.S(g, "i64 ")
    else IrType.Arg(g.out, g.c.types, a.ty[k]); IrCtx.S(g, " ")
    end;
    IrCtx.T(g, a.tmp[k])
  end;
  IrCtx.S(g, ")"); IrCtx.Ln(g);
  if result # 0 then IrLoc.Keep(g, result, Types.Base(g.c.types, sig)) end;
  assert((result = 0) = (Types.Base(g.c.types, sig) = Types.NoType), 60);
  return result
end Emit;

(*@ purpose: Дописать список формальных параметров сигнатуры sig для заголовка define или
      declare: скаляр-значение -- %p.o, остальное (адреса) -- %p.o или %v.o, длины --
      %v.o.lK. Объекты параметров -- objs[0..count) (0 -- без имён, для declare).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (sig >= 1) & (sig < Types.Count(g.c.types)) & (Types.Kind(g.c.types, sig) = Types.KProc)
    pre 22: (count = 0) or (count = Types.MemberCount(g.c.types, sig))
    modifies: g.out^
    example: для (x: integer; var s: array of char) дописывает
      (i32 %p.5, ptr %v.6, i64 %v.6.l0)
*)
procedure Params*(g: IrCtx.Gen; sig: integer; var objs: array of integer; count: integer);
  var k, t, d, o: integer; first, byAddr: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((sig >= 1) & (sig < Types.Count(g.c.types)) & (Types.Kind(g.c.types, sig) = Types.KProc),
    21);
  assert((count = 0) or (count = Types.MemberCount(g.c.types, sig)), 22);
  IrCtx.S(g, "("); first := true;
  for k := 0 to Types.MemberCount(g.c.types, sig) - 1 do
    if ~first then IrCtx.S(g, ", ") end;
    first := false;
    t := Types.MemberType(g.c.types, sig, k); o := 0;
    if count > 0 then o := objs[k] end;
    byAddr := (Types.MemberFlag(g.c.types, sig, k) = 1) or ~IrType.IsScalar(g.c.types, t);
    if byAddr then IrCtx.S(g, "ptr") else IrType.Arg(g.out, g.c.types, t) end;
    if o > 0 then
      if Types.MemberFlag(g.c.types, sig, k) = 1 then IrCtx.S(g, " %v.") else IrCtx.S(g, " %p.")
      end;
      IrCtx.I(g, o)
    end;
    for d := 0 to IrType.OpenDims(g.c.types, t) - 1 do
      IrCtx.S(g, ", i64");
      if o > 0 then IrCtx.S(g, " %v."); IrCtx.I(g, o); IrCtx.S(g, ".l"); IrCtx.I(g, d) end
    end
  end;
  IrCtx.S(g, ")")
end Params;

(*@ purpose: Параметр o процедуры proc передаётся значением и копируется в начале процедуры в
      свою ячейку %v.o; var-параметр и открытый массив, который можно не копировать
      (IrShare.Shared), -- нет: %v.o -- адрес.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (o < Symbols.ObjCount(g.c.syms))
    pre 22: Ast.IsNode(g.c.tree, proc) & (Ast.Kind(g.c.tree, proc) = Ast.NProcDecl)
    modifies: -
    example: NeedsCopy(g, proc, параметр-значение x: integer) = true
*)
procedure NeedsCopy*(g: IrCtx.Gen; proc, o: integer): boolean;
  var result: boolean; t: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (o < Symbols.ObjCount(g.c.syms)), 21);
  assert(Ast.IsNode(g.c.tree, proc) & (Ast.Kind(g.c.tree, proc) = Ast.NProcDecl), 22);
  result := Symbols.Get(g.c.syms, o, Symbols.FKind) = Symbols.OParam;
  t := short(Symbols.Get(g.c.syms, o, Symbols.FType));
  if result & (IrType.OpenDims(g.c.types, t) > 0) then result := ~IrShare.Shared(g, proc, o) end;
  return result
end NeedsCopy;

end IrCall.
