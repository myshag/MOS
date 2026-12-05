(*@ module: IrModule
    kind: lib
    purpose: Модуль в IR: имя для ловушек, глобальные переменные, строковые и вещественные
      константы, процедуры и функция тела @"M.%init".
    note: Вид вывода mode: Plain -- модуль программы; Std -- стандартный модуль; Stub -- сервис
      в программе клиента: только константы, а процедуры -- заглушки (IrService.Client).
      Строковые константы (и локальные в процедурах) -- глобальные @.c.o (IrLit.Define).
      Вещественные константы -- глобальные переменные @.c.o, которые получают значение в
      начале @"M.%init" (их выражения -- литерал, знак и имя другой константы). У
      стандартного модуля процедуры только объявляются, а переменные -- внешние: их
      определяет рантайм. Builtin -- встроенный модуль Machine: его функции выводит
      IrSystem, здесь их нет.
*)
module IrModule;

import Ast, IrBuf, IrCtx, IrExpr, IrLit, IrNode, IrProc;

const
  Plain* = 0; Std* = 1; Stub* = 2; Builtin* = 3;   (* вид вывода модуля *)

(*@ purpose: Дописать в g.out имя глобального объекта описания d модуля: @"M.имя".
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, d)
    modifies: g.out^
    example: для var x модуля M -- @"M.x"
*)
procedure Name(g: IrCtx.Gen; d: integer);
  var s: array IrCtx.NameLen of char; k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, d), 21);
  k := Ast.Str(g.c.tree, d); s[0] := 0X;
  if (k >= 0) & (Ast.StringLength(g.c.tree, k) < len(s)) then Ast.GetString(g.c.tree, k, s) end;
  IrCtx.S(g, "@"); IrCtx.S(g, 22X); IrCtx.S(g, g.modName); IrCtx.S(g, ".");
  IrCtx.S(g, s); IrCtx.S(g, 22X)
end Name;

(*@ purpose: Описать константу d (строковую -- в g.glob, вещественную -- переменной @.c.o в
      g.out); целые и прочие константы в IR не нужны.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, d) & (Ast.Kind(g.c.tree, d) = Ast.NConstDecl)
    modifies: g^, g.out^, g.glob^
    example: const S = "abc" -- @.c.o = private unnamed_addr constant [4 x i8] c"abc\00"
*)
procedure Const(g: IrCtx.Gen; d: integer);
  var o, t: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, d) & (Ast.Kind(g.c.tree, d) = Ast.NConstDecl), 21);
  o := IrCtx.ObjOf(g, d); t := IrCtx.TypeOf(g, d);
  if (o = 0) or (t = 0) then (* ошибка описания *)
  elsif IrNode.IsString(g, t) then IrLit.Define(g, o, Ast.Child(g.c.tree, d, 0))
  elsif IrNode.IsReal(g, t) then
    IrCtx.S(g, "@.c."); IrCtx.I(g, o); IrCtx.S(g, " = internal global "); IrCtx.M(g, t);
    IrCtx.S(g, " zeroinitializer"); IrCtx.Ln(g)
  end
end Const;

(*@ purpose: Присвоить в теле модуля значения вещественных констант из списка описаний first
      (узла-владельца n).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^
    example: const R = -1.5 -- store float ..., ptr @.c.o
*)
procedure InitReals(g: IrCtx.Gen; n, first: integer);
  var d, o, t, v: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  d := first;
  (*@ invariant -: вещественные константы до d получили значения
      variant: n - d
  *)
  while (d # Ast.NoNode) & (d < n) do
    o := IrCtx.ObjOf(g, d); t := IrCtx.TypeOf(g, d);
    if (Ast.Kind(g.c.tree, d) = Ast.NConstDecl) & (o # 0) & (t # 0) & IrNode.IsReal(g, t) then
      v := IrExpr.Scalar(g, Ast.Child(g.c.tree, d, 0), t);
      IrCtx.Ins(g, "store "); IrCtx.V(g, t); IrCtx.S(g, " "); IrCtx.T(g, v);
      IrCtx.S(g, ", ptr @.c."); IrCtx.I(g, o); IrCtx.Ln(g)
    elsif Ast.Kind(g.c.tree, d) = Ast.NProcDecl then InitReals(g, d, Ast.Child(g.c.tree, d, 2))
    end;
    d := Ast.Next(g.c.tree, d)
  end
end InitReals;

(*@ purpose: Описания списка first (узла-владельца n; root -- корень модуля) на уровне
      программы: константы, глобальные переменные модуля (у Std -- внешние, у Stub -- нет),
      локальные константы процедур.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: g^, g.out^, g.glob^
    example: var x: integer -- @"M.x" = internal global i32 zeroinitializer
*)
procedure Data(g: IrCtx.Gen; n, root, first, mode: integer);
  var d, k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  d := first;
  (*@ invariant -: описания до d записаны
      variant: n - d
  *)
  while (d # Ast.NoNode) & (d < n) do
    k := Ast.Kind(g.c.tree, d);
    if k = Ast.NConstDecl then Const(g, d)
    elsif (k = Ast.NVarDecl) & (IrCtx.TypeOf(g, d) # 0) & (n = root) & (mode # Stub) then
      Name(g, d);
      if mode = Std then IrCtx.S(g, " = external global "); IrCtx.M(g, IrCtx.TypeOf(g, d))
      else
        IrCtx.S(g, " = internal global "); IrCtx.M(g, IrCtx.TypeOf(g, d));
        IrCtx.S(g, " zeroinitializer"); IrProc.Root(g, d)
      end;
      IrCtx.Ln(g)
    elsif k = Ast.NProcDecl then Data(g, d, root, Ast.Child(g.c.tree, d, 2), mode)
    end;
    d := Ast.Next(g.c.tree, d)
  end
end Data;

(*@ purpose: Весь модуль с корнем root в prog; mode -- вид вывода (Plain, Std, Stub, Builtin).
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    pre 22: (mode >= Plain) & (mode <= Builtin)
    modifies: g^, g.out^, g.entry^, g.glob^, g.c.names^, prog^
    example: Module(g, root, Plain, prog) для модуля программы
*)
procedure Module*(g: IrCtx.Gen; root, mode: integer; prog: IrBuf.Buf);
  var d, k: integer;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  assert((mode >= Plain) & (mode <= Builtin), 22);
  IrProc.Begin(g, 0);
  k := 0;
  (*@ invariant -: g.modName[0..k) не содержит 0X
      variant: len(g.modName) - k
  *)
  while (k < len(g.modName)) & (g.modName[k] # 0X) do inc(k) end;
  IrCtx.S(g, "@"); IrCtx.S(g, 22X); IrCtx.S(g, g.modName); IrCtx.S(g, ".%name");
  IrCtx.S(g, 22X); IrCtx.S(g, " = private unnamed_addr constant ["); IrCtx.I(g, k + 1);
  IrCtx.S(g, " x i8] "); IrBuf.Quoted(g.out, g.modName, k); IrCtx.Ln(g);
  Data(g, root, root, Ast.Child(g.c.tree, root, 1), mode);
  IrBuf.Move(prog, g.out); IrBuf.Move(prog, g.glob);
  d := Ast.Child(g.c.tree, root, 1);
  (*@ invariant -: процедуры до d записаны
      variant: root - d
  *)
  while (d # Ast.NoNode) & (d < root) do
    k := Ast.Kind(g.c.tree, d);
    if (k # Ast.NProcDecl) or (IrCtx.ObjOf(g, d) = 0) or (mode >= Stub) then (* нет функции *)
    elsif mode = Std then IrProc.Declare(g, d, prog)
    else IrProc.Proc(g, d, prog)
    end;
    d := Ast.Next(g.c.tree, d)
  end;
  IrProc.Begin(g, 0);
  IrCtx.S(g, "define internal void @"); IrCtx.S(g, 22X); IrCtx.S(g, g.modName);
  IrCtx.S(g, ".%init"); IrCtx.S(g, 22X); IrCtx.S(g, "() noredzone {"); IrCtx.Ln(g);
  IrBuf.Move(prog, g.out);
  InitReals(g, root, Ast.Child(g.c.tree, root, 1));
  if mode = Stub then IrProc.Finish(g, prog, 0) else IrProc.Body(g, root, prog) end
end Module;

end IrModule.
