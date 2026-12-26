(*@ module: IrCtx
    kind: lib
    purpose: Состояние генерации IR и общие приёмы: временные значения, метки, переходы,
      проверки времени выполнения.
    note: Открытая структура данных без инварианта (M-5). c -- контекст проверенного модуля
      (дерево, семантика, таблицы); out -- текст текущей функции; glob -- отложенные
      глобальные описания (строковые константы), выводятся после функции; entry -- команды
      alloca начала функции (Slot), их ставит IrProc перед телом. Временные значения %t.k и
      метки L.k нумеруются в пределах программы. После каждого перехода, возврата и ловушки
      сразу начинается новый блок с новой меткой (Term), поэтому код после них (даже
      недостижимый) всегда стоит в блоке; Place перед меткой переходит на неё из текущего
      блока. Значения не передаются между блоками через phi: для этого служат ячейки Slot.
      Ловушки вызывают @okc_trap с именем модуля @"M.%name" (его описывает IrModule).
      Точный сборщик (docs/IR.md, раздел 3): пока gcOn, функция ведёт кадр теневого стека --
      ячейки %gc.slots для промежуточных указателей (Spill) и тройки переменных с
      указателями (IrGc.Var); Frame строит кадр в entry, Pop снимает его перед ret. roots --
      записи корней-глобальных переменных (nroots штук), descs -- типы с выведенным
      описателем сборщика.
*)
module IrCtx;

import Ast, CheckCtx, IrBuf, IrType, ModKind, Sem, Types;

const
  NameLen* = 64;
  MaxMods* = 256;      (* наибольшее число модулей программы вместе со стандартными *)
  (* виды ловушек (docs/IR.md, раздел 6) *)
  TrapAssert* = 1; TrapIndex* = 2; TrapNil* = 3; TrapDiv* = 4; TrapCase* = 5;
  TrapNoReturn* = 9; TrapSlot* = 10; TrapLost* = 11;
  TrapPre* = 15;       (* нарушено предусловие процедуры сервиса, вызванной клиентом (V-6) *)
  MaxLayouts* = 1024;  (* наибольшее число раскладок линейных указателей в программе *)
  MaxContracts* = 256; (* наибольшее число контрактов с описателем в программе *)
  MaxDescs* = 4096;    (* наибольшее число описателей сборщика в программе *)

type
  Gen* = pointer to GenDesc;
  GenDesc* = record
    c*: CheckCtx.Ctx;
    out*: IrBuf.Buf;
    glob*: IrBuf.Buf;
    entry*: IrBuf.Buf;
    modName*: array NameLen of char;
    temps*: integer;       (* выдано временных значений *)
    labels*: integer;      (* выдано меток *)
    strings*: integer;     (* выдано строковых констант @.s.k *)
    resType*: integer;     (* тип результата текущей процедуры; 0 -- процедура без результата *)
    nmods*: integer;       (* известные модули: области описаний и имена *)
    modScopes*: array MaxMods of integer;
    modNames*: array MaxMods of array NameLen of char;
    proc*: integer;        (* узел текущей процедуры; 0 -- тело модуля или служебная функция *)
    nlayouts*: integer;                 (* линейные указатели с выведенной раскладкой *)
    layouts*: array MaxLayouts of integer;   (* (IrLayout) *)
    ncontracts*: integer;               (* контракты с выведенным описателем (IrLayout) *)
    contracts*: array MaxContracts of integer;
    held*: IrBuf.Buf;                   (* основной вывод на время Divert; иначе nil *)
    serving*: boolean;                  (* модуль -- корень-сервис (сервер) *)
    system*: boolean;                   (* модуль вида system: функции без замен на memcpy (Y-3) *)
    preKind*: integer;                  (* временное с видом ловушки предусловий; 0 -- нет *)
    gcOn*: boolean;                     (* функция ведёт кадр теневого стека *)
    gcSlots*, gcVars*: integer;         (* выдано ячеек и троек кадра *)
    roots*: IrBuf.Buf;                  (* записи корней-глобальных переменных через ", " *)
    nroots*: integer;
    ndescs*: integer;                   (* типы с описателем сборщика (IrGc) *)
    descs*: array MaxDescs of integer
  end;

(*@ purpose: Новое состояние без модуля.
    post 60: (result # nil) & (result.c = nil) & (result.temps = 0)
    modifies: -
    example: g := New(); затем g.c := контекст модуля
*)
procedure New*(): Gen;
  var result: Gen;
begin
  new(result);
  result.c := nil; result.out := IrBuf.New(); result.glob := IrBuf.New();
  result.entry := IrBuf.New();
  result.modName[0] := 0X;
  result.temps := 0; result.labels := 0; result.strings := 0; result.resType := Types.NoType;
  result.nmods := 0; result.proc := 0; result.nlayouts := 0;
  result.ncontracts := 0; result.held := nil; result.serving := false; result.preKind := 0;
  result.system := false; result.gcOn := false; result.gcSlots := 0; result.gcVars := 0;
  result.roots := IrBuf.New(); result.nroots := 0; result.ndescs := 0;
  assert((result # nil) & (result.c = nil) & (result.temps = 0), 60);
  return result
end New;

(*@ purpose: Новый номер временного значения.
    pre 20: g # nil
    pre 21: g.temps < max(integer)
    post 60: result = g.temps
    modifies: g^
    example: первый вызов даёт 1
*)
procedure Temp*(g: Gen): integer;
  var result: integer;
begin
  assert(g # nil, 20);
  assert(g.temps < max(integer), 21);
  inc(g.temps); result := g.temps;
  assert(result = g.temps, 60);
  return result
end Temp;

(*@ purpose: Новый номер метки.
    pre 20: g # nil
    pre 21: g.labels < max(integer)
    post 60: result = g.labels
    modifies: g^
    example: первый вызов даёт 1
*)
procedure Label*(g: Gen): integer;
  var result: integer;
begin
  assert(g # nil, 20);
  assert(g.labels < max(integer), 21);
  inc(g.labels); result := g.labels;
  assert(result = g.labels, 60);
  return result
end Label;

(*@ purpose: Тип узла n по семантике модуля.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: -
    example: для литерала 1 -- Types.TInt
*)
procedure TypeOf*(g: Gen; n: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  result := Sem.TypeOf(g.c.sem, n);
  return result
end TypeOf;

(*@ purpose: Объект, названный узлом n (Symbols.NoObj, если нет).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: -
    example: для имени переменной x -- объект x
*)
procedure ObjOf*(g: Gen; n: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  result := Sem.ObjOf(g.c.sem, n);
  return result
end ObjOf;

(*@ purpose: Узел n -- константа с известным значением (целое, знак, boolean, множество).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: -
    example: для 2 + 3 -- истина
*)
procedure IsConst*(g: Gen; n: integer): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  result := Sem.IsConst(g.c.sem, n);
  return result
end IsConst;

(*@ purpose: Значение константы узла n.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & IsConst(g, n)
    modifies: -
    example: для 2 + 3 -- 5
*)
procedure Value*(g: Gen; n: integer): longint;
  var result: longint;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & IsConst(g, n), 21);
  result := Sem.Value(g.c.sem, n);
  return result
end Value;

(*@ purpose: Дописать в out имя временного значения %t.k.
    pre 20: g # nil
    pre 21: k >= 1
    modifies: g.out^
    example: T(g, 5) дописывает %t.5
*)
procedure T*(g: Gen; k: integer);
begin
  assert(g # nil, 20);
  assert(k >= 1, 21);
  IrBuf.Str(g.out, "%t."); IrBuf.Int(g.out, k)
end T;

(*@ purpose: Дописать в out начало команды с результатом: "  %t.k = ".
    pre 20: g # nil
    pre 21: k >= 1
    modifies: g.out^
    example: Def(g, 5) дописывает "  %t.5 = "
*)
procedure Def*(g: Gen; k: integer);
begin
  assert(g # nil, 20);
  assert(k >= 1, 21);
  IrBuf.Str(g.out, "  "); T(g, k); IrBuf.Str(g.out, " = ")
end Def;

(*@ purpose: Дописать в out начало команды без результата: два пробела и text.
    pre 20: g # nil
    modifies: g.out^
    example: Ins(g, "store i32 ")
*)
procedure Ins*(g: Gen; text: array of char);
begin
  assert(g # nil, 20);
  IrBuf.Str(g.out, "  "); IrBuf.Str(g.out, text)
end Ins;

(*@ purpose: Дописать в out текст text.
    pre 20: g # nil
    modifies: g.out^
    example: S(g, ", ")
*)
procedure S*(g: Gen; text: array of char);
begin
  assert(g # nil, 20);
  IrBuf.Str(g.out, text)
end S;

(*@ purpose: Дописать в out целое v.
    pre 20: g # nil
    modifies: g.out^
    example: I(g, 12)
*)
procedure I*(g: Gen; v: longint);
begin
  assert(g # nil, 20);
  IrBuf.Int(g.out, v)
end I;

(*@ purpose: Закончить строку out.
    pre 20: g # nil
    modifies: g.out^
    example: Ln(g)
*)
procedure Ln*(g: Gen);
begin
  assert(g # nil, 20);
  IrBuf.Ln(g.out)
end Ln;

(*@ purpose: Дописать тип значения t в регистре (IrType.Val).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types))
    modifies: g.out^
    example: V(g, Types.TBool) дописывает i1
*)
procedure V*(g: Gen; t: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)), 21);
  IrType.Val(g.out, g.c.types, t)
end V;

(*@ purpose: Дописать тип t в памяти (IrType.Mem).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & ~IrType.IsOpen(g.c.types, t)
    modifies: g.out^
    example: M(g, Types.TBool) дописывает i8
*)
procedure M*(g: Gen; t: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & ~IrType.IsOpen(g.c.types, t), 21);
  IrType.Mem(g.out, g.c.types, t)
end M;

(*@ purpose: Начать блок с меткой l (текущий блок уже закончен).
    pre 20: g # nil
    pre 21: (l >= 1) & (l <= g.labels)
    modifies: g.out^
*)
procedure Start(g: Gen; l: integer);
begin
  assert(g # nil, 20);
  assert((l >= 1) & (l <= g.labels), 21);
  IrBuf.Str(g.out, "L."); IrBuf.Int(g.out, l); IrBuf.Char(g.out, ":"); IrBuf.Ln(g.out)
end Start;

(*@ purpose: Начать новый блок с новой меткой после команды-перехода (br, ret, unreachable).
    pre 20: g # nil
    pre 21: g.labels < max(integer)
    modifies: g^, g.out^
    example: после ret void -- Term(g)
*)
procedure Term*(g: Gen);
begin
  assert(g # nil, 20);
  assert(g.labels < max(integer), 21);
  Start(g, Label(g))
end Term;

(*@ purpose: Перейти из текущего блока на метку l и начать блок l.
    pre 20: g # nil
    pre 21: (l >= 1) & (l <= g.labels)
    modifies: g.out^
    example: Place(g, 3) дописывает br label %L.3 и строку L.3:
*)
procedure Place*(g: Gen; l: integer);
begin
  assert(g # nil, 20);
  assert((l >= 1) & (l <= g.labels), 21);
  Ins(g, "br label %L."); I(g, l); Ln(g);
  Start(g, l)
end Place;

(*@ purpose: Закончить блок безусловным переходом на l и начать новый (недостижимый) блок.
    pre 20: g # nil
    pre 21: (l >= 1) & (l <= g.labels)
    modifies: g^, g.out^
    example: Br(g, 3) дописывает br label %L.3 и новую метку
*)
procedure Br*(g: Gen; l: integer);
begin
  assert(g # nil, 20);
  assert((l >= 1) & (l <= g.labels), 21);
  Ins(g, "br label %L."); I(g, l); Ln(g);
  Term(g)
end Br;

(*@ purpose: Закончить блок условным переходом по значению i1 cond (на yes или no) и начать
      новый (недостижимый) блок.
    pre 20: g # nil
    pre 21: (cond >= 1) & (cond <= g.temps)
    pre 22: (yes >= 1) & (yes <= g.labels) & (no >= 1) & (no <= g.labels)
    modifies: g^, g.out^
    example: CondBr(g, 4, 1, 2) дописывает br i1 %t.4, label %L.1, label %L.2
*)
procedure CondBr*(g: Gen; cond, yes, no: integer);
begin
  assert(g # nil, 20);
  assert((cond >= 1) & (cond <= g.temps), 21);
  assert((yes >= 1) & (yes <= g.labels) & (no >= 1) & (no <= g.labels), 22);
  Ins(g, "br i1 "); T(g, cond); S(g, ", label %L."); I(g, yes); S(g, ", label %L."); I(g, no);
  Ln(g);
  Term(g)
end CondBr;

(*@ purpose: Дописать вызов @okc_trap с видом kind, кодом code и строкой line и unreachable;
      у предусловия процедуры сервера вид -- временное g.preKind (V-6).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (kind >= 1) & (line >= 0)
    modifies: g.out^
*)
procedure CallTrap(g: Gen; kind, code, line: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((kind >= 1) & (line >= 0), 21);
  Ins(g, "call void @okc_trap(i32 ");
  if (kind = TrapAssert) & (code >= 20) & (code < 60) & (g.preKind > 0) then T(g, g.preKind)
  else I(g, kind)
  end;
  S(g, ", i32 "); I(g, code);
  S(g, ", ptr @"); IrBuf.Char(g.out, 22X); S(g, g.modName); S(g, ".%name");
  IrBuf.Char(g.out, 22X); S(g, ", i32 "); I(g, line); S(g, ")"); Ln(g);
  Ins(g, "unreachable"); Ln(g)
end CallTrap;

(*@ purpose: Вызвать ловушку вида kind с кодом code на строке line; затем новый блок.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (kind >= 1) & (line >= 0)
    modifies: g^, g.out^
    example: Trap(g, TrapCase, 0, 12) -- нет подходящей метки case в строке 12
*)
procedure Trap*(g: Gen; kind, code, line: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((kind >= 1) & (line >= 0), 21);
  CallTrap(g, kind, code, line);
  Term(g)
end Trap;

(*@ purpose: Проверка времени выполнения: если значение i1 ok ложно -- ловушка kind в строке
      line; затем продолжение в новом блоке.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (ok >= 1) & (ok <= g.temps)
    pre 22: (kind >= 1) & (line >= 0)
    modifies: g^, g.out^
    example: Check(g, t, TrapIndex, 7) -- проверка индекса в строке 7
*)
procedure Check*(g: Gen; ok, kind, line: integer);
  var yes, no: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((ok >= 1) & (ok <= g.temps), 21);
  assert((kind >= 1) & (line >= 0), 22);
  yes := Label(g); no := Label(g);
  Ins(g, "br i1 "); T(g, ok); S(g, ", label %L."); I(g, yes); S(g, ", label %L."); I(g, no);
  Ln(g);
  Start(g, no);
  CallTrap(g, kind, 0, line);
  Start(g, yes)
end Check;

(*@ purpose: Ячейка в стеке для значения типа t (alloca в начале функции); результат --
      временное значение-адрес.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & ~IrType.IsOpen(g.c.types, t)
    post 60: result = g.temps
    modifies: g^, g.entry^
    example: Slot(g, Types.TBool) дописывает в entry %t.k = alloca i8
*)
procedure Slot*(g: Gen; t: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & ~IrType.IsOpen(g.c.types, t), 21);
  result := Temp(g);
  IrBuf.Str(g.entry, "  %t."); IrBuf.Int(g.entry, result); IrBuf.Str(g.entry, " = alloca ");
  IrType.Mem(g.entry, g.c.types, t); IrBuf.Ln(g.entry);
  assert(result = g.temps, 60);
  return result
end Slot;

(*@ purpose: Ячейка в стеке из bytes байт с выравниванием 8 (alloca в начале функции);
      результат -- временное значение-адрес.
    pre 20: g # nil
    pre 21: bytes >= 1
    post 60: result = g.temps
    modifies: g^, g.entry^
    example: Space(g, 16) дописывает в entry %t.k = alloca i8, i64 16, align 8
*)
procedure Space*(g: Gen; bytes: integer): integer;
  var result: integer;
begin
  assert(g # nil, 20);
  assert(bytes >= 1, 21);
  result := Temp(g);
  IrBuf.Str(g.entry, "  %t."); IrBuf.Int(g.entry, result);
  IrBuf.Str(g.entry, " = alloca i8, i64 "); IrBuf.Int(g.entry, bytes);
  IrBuf.Str(g.entry, ", align 8"); IrBuf.Ln(g.entry);
  assert(result = g.temps, 60);
  return result
end Space;

(*@ purpose: Место %v.o в стеке для переменной или параметра o типа t (alloca в начале
      функции).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (o >= 1) & (t >= 1) & (t < Types.Count(g.c.types)) & ~IrType.IsOpen(g.c.types, t)
    modifies: g.entry^
    example: Alloca(g, 12, TInt) -- %v.12 = alloca i32
*)
procedure Alloca*(g: Gen; o, t: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((o >= 1) & (t >= 1) & (t < Types.Count(g.c.types)) & ~IrType.IsOpen(g.c.types, t), 21);
  IrBuf.Str(g.entry, "  %v."); IrBuf.Int(g.entry, o); IrBuf.Str(g.entry, " = alloca ");
  IrType.Mem(g.entry, g.c.types, t); IrBuf.Ln(g.entry)
end Alloca;

(*@ purpose: Строка узла n (для ловушек).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, n)
    modifies: -
    example: для узла в строке 5 результат 5
*)
procedure Line*(g: Gen; n: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, n), 21);
  result := Ast.Line(g.c.tree, n);
  return result
end Line;

(*@ purpose: Временное значение типа t с константой v (целое, знак, boolean, множество):
      %t.k = bitcast T v to T.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: (t >= 1) & (t < Types.Count(g.c.types)) & IrType.IsScalar(g.c.types, t)
    post 60: result = g.temps
    modifies: g^, g.out^
    example: Const(g, Types.TInt, 42) дописывает %t.1 = bitcast i32 42 to i32
*)
procedure Const*(g: Gen; t: integer; v: longint): integer;
  var result, k: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert((t >= 1) & (t < Types.Count(g.c.types)) & IrType.IsScalar(g.c.types, t), 21);
  result := Temp(g); k := Types.Kind(g.c.types, t);
  Def(g, result); S(g, "bitcast "); V(g, t); S(g, " ");
  if k = Types.TBool then
    if v # 0 then S(g, "true") else S(g, "false") end
  elsif (k = Types.TNil) or (k = Types.KPointer) or (k = Types.KProc)
      or (k = Types.KEndpoint) then S(g, "null")
  elsif k = Types.TChar then I(g, v mod 256)
  elsif k = Types.TSet then I(g, v - (v div 2147483648) * 4294967296)
  else I(g, v)
  end;
  S(g, " to "); V(g, t); Ln(g);
  assert(result = g.temps, 60);
  return result
end Const;

(*@ purpose: Значение v целого типа t (integer или longint) как i64.
    pre 20: (g # nil) & (g.c # nil)
    pre 21: v >= 1
    pre 22: (t = Types.TInt) or (t = Types.TLong)
    modifies: g^, g.out^
    example: для v типа integer дописывает sext i32 к i64
*)
procedure Wide*(g: Gen; v, t: integer): integer;
  var result: integer;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(v >= 1, 21);
  assert((t = Types.TInt) or (t = Types.TLong), 22);
  result := v;
  if t = Types.TInt then
    result := Temp(g); Def(g, result); S(g, "sext i32 "); T(g, v); S(g, " to i64"); Ln(g)
  end;
  return result
end Wide;

(*@ purpose: Направить вывод в новый буфер (служебная функция посреди функции процедуры);
      Restore переносит его в g.glob и возвращает основной вывод.
    pre 20: (g # nil) & (g.held = nil)
    post 60: (g.held # nil) & (IrBuf.Length(g.out) = 0)
    modifies: g^
    example: Divert(g); ... define internal void @okc.task.12 ...; Restore(g)
*)
procedure Divert*(g: Gen);
begin
  assert((g # nil) & (g.held = nil), 20);
  g.held := g.out; g.out := IrBuf.New();
  assert((g.held # nil) & (IrBuf.Length(g.out) = 0), 60)
end Divert;

(*@ purpose: Перенести отведённый вывод в g.glob и вернуть основной вывод (после Divert).
    pre 20: (g # nil) & (g.held # nil)
    post 60: g.held = nil
    modifies: g^, g.glob^
    example: Restore(g) после Divert(g)
*)
procedure Restore*(g: Gen);
begin
  assert((g # nil) & (g.held # nil), 20);
  IrBuf.Move(g.glob, g.out); g.out := g.held; g.held := nil;
  assert(g.held = nil, 60)
end Restore;

(*@ purpose: Сохранить указатель v в новую ячейку кадра теневого стека (%gc.sK -- адрес
      ячейки K, его выводит Frame), чтобы сборщик видел его до конца функции; вне кадра (не
      gcOn или во время Divert) -- ничего; временных значений не тратит.
    pre 20: g # nil
    pre 21: (v >= 1) & (v <= g.temps)
    modifies: g^, g.out^
    example: store ptr %t.8, ptr %gc.s0
*)
procedure Spill*(g: Gen; v: integer);
begin
  assert(g # nil, 20);
  assert((v >= 1) & (v <= g.temps), 21);
  if g.gcOn & (g.held = nil) then
    Ins(g, "store ptr "); T(g, v); S(g, ", ptr %gc.s"); I(g, g.gcSlots); Ln(g);
    inc(g.gcSlots)
  end
end Spill;

(*@ purpose: Снять кадр теневого стека перед возвратом из функции (вне кадра -- ничего).
    pre 20: g # nil
    modifies: g.out^
    example: store ptr %gc.prev, ptr %gc.top
*)
procedure Pop*(g: Gen);
begin
  assert(g # nil, 20);
  if g.gcOn & (g.held = nil) then Ins(g, "store ptr %gc.prev, ptr %gc.top"); Ln(g) end
end Pop;

(*@ purpose: Дописать в b адрес слова k кадра (%gc.fk) и начало записи в него: "store ty ".
    pre 20: (b # nil) & (k >= 1)
    modifies: b^
    example: Word(b, 1, "i64 ") -- затем число ячеек и Close
*)
procedure Word(b: IrBuf.Buf; k: integer; ty: array of char);
begin
  assert((b # nil) & (k >= 1), 20);
  IrBuf.Str(b, "  %gc.f"); IrBuf.Int(b, k);
  IrBuf.Str(b, " = getelementptr i64, ptr %gc.frame, i64 "); IrBuf.Int(b, k); IrBuf.Ln(b);
  IrBuf.Str(b, "  store "); IrBuf.Str(b, ty)
end Word;

(*@ purpose: Закончить запись в слово k кадра (после Word).
    pre 20: (b # nil) & (k >= 1)
    modifies: b^
    example: Close(b, 1) -- ", ptr %gc.f1"
*)
procedure Close(b: IrBuf.Buf; k: integer);
begin
  assert((b # nil) & (k >= 1), 20);
  IrBuf.Str(b, ", ptr %gc.f"); IrBuf.Int(b, k); IrBuf.Ln(b)
end Close;

(*@ purpose: Дописать в entry обнулённый массив n слов типа ty с именем %gc.name.
    pre 20: (b # nil) & (n >= 1)
    modifies: b^
    example: Zeroed(b, "frame", "i64", 7)
*)
procedure Zeroed(b: IrBuf.Buf; name, ty: array of char; n: integer);
begin
  assert((b # nil) & (n >= 1), 20);
  IrBuf.Str(b, "  %gc."); IrBuf.Str(b, name); IrBuf.Str(b, " = alloca "); IrBuf.Str(b, ty);
  IrBuf.Str(b, ", i64 "); IrBuf.Int(b, n); IrBuf.Ln(b);
  IrBuf.Str(b, "  call void @llvm.memset.p0.i64(ptr %gc."); IrBuf.Str(b, name);
  IrBuf.Str(b, ", i8 0, i64 "); IrBuf.Int(b, 8 * n); IrBuf.Str(b, ", i1 false)"); IrBuf.Ln(b)
end Zeroed;

(*@ purpose: Дописать в entry кадр теневого стека функции: слова [предыдущий кадр, число
      ячеек, адрес ячеек, число троек] и тройки (адрес, описатель, число элементов), всё
      обнулено, и адреса ячеек %gc.sK; кадр становится вершиной @okc.gc. Без ячеек и троек
      кадра нет: Pop пишет в пустую ячейку. Затем gcOn ложно.
    pre 20: g # nil
    pre 21: (g.gcSlots >= 0) & (g.gcVars >= 0) & (g.gcVars < max(integer) div 24)
    post 60: ~g.gcOn
    modifies: g^, g.entry^
    example: %gc.frame = alloca i64, i64 7 ... store ptr %gc.frame, ptr @okc.gc
*)
procedure Frame*(g: Gen);
  var b: IrBuf.Buf; k: integer;
begin
  assert(g # nil, 20);
  assert((g.gcSlots >= 0) & (g.gcVars >= 0) & (g.gcVars < max(integer) div 24), 21);
  b := g.entry;
  if g.gcSlots + g.gcVars = 0 then
    IrBuf.Str(b, "  %gc.top = alloca ptr"); IrBuf.Ln(b);
    IrBuf.Str(b, "  %gc.prev = getelementptr i8, ptr null, i64 0"); IrBuf.Ln(b)
  else
    Zeroed(b, "frame", "i64", 4 + 3 * g.gcVars);
    if g.gcSlots > 0 then Zeroed(b, "slots", "ptr", g.gcSlots) end;
    for k := 0 to g.gcSlots - 1 do
      IrBuf.Str(b, "  %gc.s"); IrBuf.Int(b, k);
      IrBuf.Str(b, " = getelementptr ptr, ptr %gc.slots, i64 "); IrBuf.Int(b, k); IrBuf.Ln(b)
    end;
    IrBuf.Str(b, "  %gc.prev = load ptr, ptr @okc.gc"); IrBuf.Ln(b);
    IrBuf.Str(b, "  store ptr %gc.prev, ptr %gc.frame"); IrBuf.Ln(b);
    Word(b, 1, "i64 "); IrBuf.Int(b, g.gcSlots); Close(b, 1);
    if g.gcSlots > 0 then Word(b, 2, "ptr %gc.slots"); Close(b, 2) end;
    Word(b, 3, "i64 "); IrBuf.Int(b, g.gcVars); Close(b, 3);
    IrBuf.Str(b, "  store ptr %gc.frame, ptr @okc.gc"); IrBuf.Ln(b);
    IrBuf.Str(b, "  %gc.top = getelementptr i8, ptr @okc.gc, i64 0"); IrBuf.Ln(b)
  end;
  g.gcOn := false;
  assert(~g.gcOn, 60)
end Frame;

(*@ purpose: Имя сервиса модуля root из клаузы path его заголовка (V-15); ложь -- клаузы нет
      (имя -- /svc/Имя модуля).
    pre 20: (g # nil) & (g.c # nil)
    modifies: path
    example: Path(g, root, path) для сервиса с path: /dev/net -- истина, path = "/dev/net"
*)
procedure Path*(g: Gen; root: integer; var path: array of char): boolean;
  var result: boolean;
begin
  assert((g # nil) & (g.c # nil), 20);
  result := ModKind.Path(g.c.tree, root, path);
  return result
end Path;

end IrCtx.
