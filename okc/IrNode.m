(*@ module: IrNode
    kind: lib
    purpose: Сведения об узлах и типах проверенного модуля для генератора: форма выражения,
      дети узла, операции, классы типов, сигнатуры.
    note: Скрывает от рекурсивных модулей генерации (IrExpr, IrStmt) дерево, таблицы
      объектов и типов, чтобы им хватало немногих импортов. Форма выражения (Form) говорит,
      как получить его значение или место: константа, литерал, переменная, выбор поля и т. д.
*)
module IrNode;

import Ast, CheckCtx, IrCtx, Scan, Symbols, Types, TypeRel;

const
  (* формы выражений *)
  FOther* = 0; FConst* = 1; FString* = 2; FReal* = 3; FRealConst* = 4; FNil* = 5; FProc* = 6;
  FVar* = 7; FField* = 8; FIndex* = 9; FDeref* = 10; FUnary* = 11; FBinary* = 12; FSet* = 13;
  FCall* = 14;
  (* классы бинарных операций *)
  CArith* = 0; CAnd* = 1; COr* = 2; CIn* = 3; CRel* = 4;
  (* типы *)
  TBool* = Types.TBool; TChar* = Types.TChar; TInt* = Types.TInt; TLong* = Types.TLong;
  TSet* = Types.TSet;

(*@ purpose: Вид узла n (Ast.NIdent и т. д.).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: -
    example: Kind(g, узел if) = Ast.NIf
*)
procedure Kind*(g: IrCtx.Gen; n: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  result := Ast.Kind(g.c.tree, n);
  return result
end Kind;

(*@ purpose: Ребёнок номер slot узла n (Ast.NoNode, если нет).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (slot >= 0) & (slot <= 3)
    modifies: -
    example: Child(g, n, 0) -- левый операнд бинарной операции
*)
procedure Child*(g: IrCtx.Gen; n, slot: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (slot >= 0) & (slot <= 3), 21);
  result := Ast.Child(g.c.tree, n, slot);
  return result
end Child;

(*@ purpose: Следующий за n узел списка (Ast.NoNode в конце).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: -
    example: Next(g, первый аргумент) -- второй аргумент
*)
procedure Next*(g: IrCtx.Gen; n: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  result := Ast.Next(g.c.tree, n);
  return result
end Next;

(*@ purpose: Число из поля val узла n как integer (код операции, признак).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: -
    example: Op(g, узел a + b) = Scan.Plus
*)
procedure Op*(g: IrCtx.Gen; n: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  result := short(Ast.Val(g.c.tree, n));
  return result
end Op;

(*@ purpose: Вид объекта o (Symbols.OVar и т. д.); 0 при o = NoObj.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 0) & (o < Symbols.ObjCount(g.c.syms))
    modifies: -
    example: для переменной -- Symbols.OVar
*)
procedure ObjKind(g: IrCtx.Gen; o: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 0) & (o < Symbols.ObjCount(g.c.syms)), 21);
  result := 0;
  if o # Symbols.NoObj then result := short(Symbols.Get(g.c.syms, o, Symbols.FKind)) end;
  return result
end ObjKind;

(*@ purpose: Форма обозначения n, называющего объект (имя или член модуля).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: -
    example: для имени процедуры -- FProc
*)
procedure Named(g: IrCtx.Gen; n: integer): integer;
  var result, k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  k := ObjKind(g, IrCtx.ObjOf(g, n));
  if k = Symbols.OConst then result := FRealConst
  elsif k = Symbols.OProc then result := FProc
  elsif (k >= Symbols.OVar) & (k <= Symbols.OVarParam) then result := FVar
  else result := FOther
  end;
  return result
end Named;

(*@ purpose: Форма выражения n: как получить его значение или место.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    post 60: (result >= FOther) & (result <= FCall)
    modifies: -
    example: для x[i] -- FIndex; для 2 + 3 -- FConst; для "abc" -- FString
*)
procedure Form*(g: IrCtx.Gen; n: integer): integer;
  var result, k, t: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  k := Ast.Kind(g.c.tree, n); t := IrCtx.TypeOf(g, n);
  if (t # Types.NoType) & (Types.Kind(g.c.types, t) = Types.TString) then result := FString
  elsif IrCtx.IsConst(g, n) then result := FConst
  elsif k = Ast.NRealLit then result := FReal
  elsif k = Ast.NNil then result := FNil
  elsif (k = Ast.NIdent) or ((k = Ast.NSelect) & (IrCtx.ObjOf(g, n) # Symbols.NoObj)) then
    result := Named(g, n)
  elsif k = Ast.NSelect then result := FField
  elsif k = Ast.NIndex then result := FIndex
  elsif k = Ast.NDeref then result := FDeref
  elsif k = Ast.NUnary then result := FUnary
  elsif k = Ast.NBinary then result := FBinary
  elsif k = Ast.NSet then result := FSet
  elsif k = Ast.NCall then result := FCall
  else result := FOther
  end;
  assert((result >= FOther) & (result <= FCall), 60);
  return result
end Form;

(*@ purpose: Класс бинарной операции op.
    post 60: (result >= CArith) & (result <= CRel)
    modifies: -
    example: OpClass(Scan.KwOr) = COr
*)
procedure OpClass*(op: integer): integer;
  var result: integer;
begin
  if op = Scan.And then result := CAnd
  elsif op = Scan.KwOr then result := COr
  elsif op = Scan.KwIn then result := CIn
  elsif (op >= Scan.Eql) & (op <= Scan.Geq) then result := CRel
  else result := CArith
  end;
  assert((result >= CArith) & (result <= CRel), 60);
  return result
end OpClass;

(*@ purpose: Встроенная, которую называет узел n (Predef.BAssert и т. д.), или 0.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    post 60: result >= 0
    modifies: -
    example: для узла inc -- Predef.BInc
*)
procedure Builtin*(g: IrCtx.Gen; n: integer): integer;
  var result, o: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  result := 0; o := IrCtx.ObjOf(g, n);
  if ObjKind(g, o) = Symbols.OBuiltin then result := short(Symbols.Get(g.c.syms, o, Symbols.FAux))
  end;
  if result < 0 then result := 0 end;
  assert(result >= 0, 60);
  return result
end Builtin;

(*@ purpose: Тип результата сигнатуры sig (0 у процедуры без результата).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (sig >= 1) & (sig < Types.Count(g.c.types))
    post 60: result >= 0
    modifies: -
    example: для procedure (): integer -- TInt
*)
procedure ResultOf*(g: IrCtx.Gen; sig: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((sig >= 1) & (sig < Types.Count(g.c.types)), 21);
  result := Types.Base(g.c.types, sig);
  if result < 0 then result := 0 end;
  assert(result >= 0, 60);
  return result
end ResultOf;

(*@ purpose: Тип t -- boolean.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: IsBool(g, TBool) = true
*)
procedure IsBool*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := Types.Kind(g.c.types, t) = Types.TBool;
  return result
end IsBool;

(*@ purpose: Тип t -- вещественный (real или longreal).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: IsReal(g, TLongReal) = true
*)
procedure IsReal*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := TypeRel.IsReal(g.c.types, t);
  return result
end IsReal;

(*@ purpose: Тип t -- знак.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: IsChar(g, TChar) = true
*)
procedure IsChar*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := Types.Kind(g.c.types, t) = Types.TChar;
  return result
end IsChar;

(*@ purpose: Тип t -- строка или массив знаков (сравнивается как строка).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: для array 8 of char -- истина
*)
procedure IsText*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := (Types.Kind(g.c.types, t) = Types.TString) or TypeRel.IsCharArray(g.c.types, t);
  return result
end IsText;

(*@ purpose: Тип t -- строка (литерал или строковая константа).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: тип "abc" -- истина
*)
procedure IsString*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := Types.Kind(g.c.types, t) = Types.TString;
  return result
end IsString;

(*@ purpose: Тип t -- число (целое или вещественное).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: IsNumeric(g, TLong) = true
*)
procedure IsNumeric*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := TypeRel.IsNumeric(g.c.types, t);
  return result
end IsNumeric;

(*@ purpose: Тип t -- указатель.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: для pointer to R -- истина
*)
procedure IsPointer*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := Types.Kind(g.c.types, t) = Types.KPointer;
  return result
end IsPointer;

(*@ purpose: Тип t -- линейный указатель (значение переносится, PROCESSES.md, раздел 3).
    pre 20: (g # nil) & (g.c # nil)
    modifies: -
    example: для linear pointer to R -- истина
*)
procedure IsLinear*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := (t >= 1) & (t < Types.Count(g.c.types)) & TypeRel.IsLinearPtr(g.c.types, t);
  return result
end IsLinear;

(*@ purpose: Тип t -- nil.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: тип литерала nil -- истина
*)
procedure IsNil*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := Types.Kind(g.c.types, t) = Types.TNil;
  return result
end IsNil;

(*@ purpose: Значение типа t помещается в регистр (не массив, не запись, не строка).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: -
    example: IsScalar(g, TInt) = true
*)
procedure IsScalar*(g: IrCtx.Gen; t: integer): boolean;
  var result: boolean; k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  k := Types.Kind(g.c.types, t);
  result := (k # Types.KArray) & (k # Types.KRecord) & (k # Types.TString);
  return result
end IsScalar;

(*@ purpose: Число открытых размерностей в начале типа t.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    post 60: result >= 0
    modifies: -
    example: для array of array of char -- 2
*)
procedure OpenDims*(g: IrCtx.Gen; t: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  result := 0;
  (*@ invariant -: t -- тип после снятия result открытых размерностей
      variant: t
  *)
  while (Types.Kind(g.c.types, t) = Types.KArray) & (Types.Len(g.c.types, t) = Types.Open) do
    t := Types.Base(g.c.types, t); inc(result)
  end;
  assert(result >= 0, 60);
  return result
end OpenDims;

(*@ purpose: Общий числовой тип a и b (больший).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (a >= 1) & (a < Types.Count(g.c.types)) & (b >= 1) & (b < Types.Count(g.c.types))
    modifies: -
    example: Common(g, TInt, TLong) = TLong
*)
procedure Common*(g: IrCtx.Gen; a, b: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((a >= 1) & (a < Types.Count(g.c.types)) & (b >= 1) & (b < Types.Count(g.c.types)), 21);
  result := TypeRel.Common(g.c.types, a, b);
  return result
end Common;

(*@ purpose: Номер поля записи (или записи под указателем) bt, выбранного узлом n.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (bt >= 1) & (bt < Types.Count(g.c.types))
    modifies: g.c.names^
    example: для r.y у record x, y: integer end -- 1
*)
procedure FieldIndex*(g: IrCtx.Gen; n, bt: integer): integer;
  var result, rt: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (bt >= 1) & (bt < Types.Count(g.c.types)), 21);
  rt := bt;
  if Types.Kind(g.c.types, rt) = Types.KPointer then rt := Types.Base(g.c.types, rt) end;
  result := Types.FindMember(g.c.types, rt, CheckCtx.NameId(g.c, n));
  return result
end FieldIndex;

(*@ purpose: Число параметров сигнатуры sig.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (sig >= 1) & (sig < Types.Count(g.c.types))
    post 60: result >= 0
    modifies: -
    example: для procedure (a, b: integer) -- 2
*)
procedure Formals*(g: IrCtx.Gen; sig: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((sig >= 1) & (sig < Types.Count(g.c.types)), 21);
  result := Types.MemberCount(g.c.types, sig);
  assert(result >= 0, 60);
  return result
end Formals;

(*@ purpose: Тип параметра k сигнатуры sig.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (sig >= 1) & (sig < Types.Count(g.c.types)) & (k >= 0)
    modifies: -
    example: для procedure (x: real) и k = 0 -- TReal
*)
procedure FormalType*(g: IrCtx.Gen; sig, k: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((sig >= 1) & (sig < Types.Count(g.c.types)) & (k >= 0), 21);
  result := Types.MemberType(g.c.types, sig, k);
  return result
end FormalType;

(*@ purpose: Параметр k сигнатуры sig -- var.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (sig >= 1) & (sig < Types.Count(g.c.types)) & (k >= 0)
    modifies: -
    example: для procedure (var x: integer) и k = 0 -- истина
*)
procedure FormalIsVar*(g: IrCtx.Gen; sig, k: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((sig >= 1) & (sig < Types.Count(g.c.types)) & (k >= 0), 21);
  result := Types.MemberFlag(g.c.types, sig, k) = 1;
  return result
end FormalIsVar;

end IrNode.
