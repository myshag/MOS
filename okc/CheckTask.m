(*@ module: CheckTask
    kind: lib
    purpose: Проверка операторов spawn (K-18) и голов альтернатив select (K-14).
    note: Операторы внутри альтернатив и ветвь else проверяет CheckStmt. Переносы линейных
      аргументов spawn и мест receive проверяет CheckLinear.
*)
module CheckTask;

import Ast, CheckCtx, CheckExpr, Predef, Sem, Symbols, Types;

(*@ purpose: У процедурного типа sig есть var-параметр или параметр -- массив или запись
      (аргументы задачи копируются в её окружение по 8 байт).
    pre 20: c # nil
    pre 21: (sig >= 1) & (sig < Types.Count(c.types)) & (Types.Kind(c.types, sig) = Types.KProc)
    modifies: -
    example: для procedure (var x: integer) и для procedure (a: array of char) -- true
*)
procedure HasVar(c: CheckCtx.Ctx; sig: integer): boolean;
  var result: boolean; k, t: integer;
begin
  assert(c # nil, 20);
  assert((sig >= 1) & (sig < Types.Count(c.types)) & (Types.Kind(c.types, sig) = Types.KProc),
    21);
  result := false; k := 0;
  (*@ invariant -: result -- среди параметров 0 .. k - 1 есть var, массив или запись
      variant: Types.MemberCount(c.types, sig) - k
  *)
  while ~result & (k < Types.MemberCount(c.types, sig)) do
    t := Types.MemberType(c.types, sig, k);
    result := (Types.MemberFlag(c.types, sig, k) = 1) or (Types.Kind(c.types, t) = Types.KArray)
      or (Types.Kind(c.types, t) = Types.KRecord);
    inc(k)
  end;
  return result
end HasVar;

(*@ purpose: Проверить spawn P(a, b) (K-18): P -- имя процедуры без результата и без
      var-параметров, аргументы подходят параметрам.
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NSpawn)
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: spawn Worker(s) для procedure Worker(s: server of P)
*)
procedure Spawn*(c: CheckCtx.Ctx; n: integer);
  var t, o, sig: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NSpawn), 21);
  t := CheckExpr.Call(c, n);
  o := Sem.ObjOf(c.sem, Ast.Child(c.tree, n, 0));
  if t = Types.NoType then (* ошибка уже сообщена *)
  elsif (o = Symbols.NoObj) or (Symbols.Get(c.syms, o, Symbols.FKind) # Symbols.OProc) then
    CheckCtx.Fail(c, n, "procedure name expected")
  elsif t # CheckExpr.NoResult then CheckCtx.Fail(c, n, "task procedure must not return a result")
  else
    sig := Sem.TypeOf(c.sem, Ast.Child(c.tree, n, 0));
    if (sig > Types.NoType) & (Types.Kind(c.types, sig) = Types.KProc) & HasVar(c, sig) then
      CheckCtx.Fail(c, n, "task parameters must be scalar values")
    end
  end
end Spawn;

(*@ purpose: Проверить голову альтернативы select n: receive(e, m) или closed(e) (K-14).
    pre 20: c # nil
    pre 21: Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NAlt)
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: receive(clients, req)
*)
procedure Alt*(c: CheckCtx.Ctx; n: integer);
  var t, o, id: integer;
begin
  assert(c # nil, 20);
  assert(Ast.IsNode(c.tree, n) & (Ast.Kind(c.tree, n) = Ast.NAlt), 21);
  t := CheckExpr.Call(c, n);
  o := Sem.ObjOf(c.sem, Ast.Child(c.tree, n, 0));
  id := 0;
  if (o # Symbols.NoObj) & (Symbols.Get(c.syms, o, Symbols.FKind) = Symbols.OBuiltin) then
    id := short(Symbols.Get(c.syms, o, Symbols.FAux))
  end;
  if (id # Predef.BReceive) & (id # Predef.BClosed) & (t # Types.NoType) then
    CheckCtx.Fail(c, n, "receive or closed expected")
  end
end Alt;

end CheckTask.
