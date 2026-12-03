(*@ module: TypeRel
    kind: lib
    purpose: Отношения между типами Оберона-К: совпадение, совместимость по присваиванию, числа.
    note: Числовые типы упорядочены integer < longint < real < longreal; меньший присваивается
      большему, смешанная операция выполняется в большем. Строка совместима с массивом знаков
      достаточной длины. Совпадение типов: один и тот же номер, либо массивы одной длины с
      совпадающими элементами, либо процедурные типы с совпадающими результатом и параметрами
      (глубина сравнения ограничена MaxDepth).
*)
module TypeRel;

import Types;

const
  MaxDepth = 8;
  NestDepth = 16;   (* глубина вложенности при поиске линейных указателей *)

(*@ purpose: Ранг числового типа: integer 1, longint 2, real 3, longreal 4; иначе 0.
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    post 60: (result >= 0) & (result <= 4)
    modifies: -
    example: Rank(t, Types.TLong) = 2
*)
procedure Rank(t: Types.Table; a: integer): integer;
  var result, k: integer;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  k := Types.Kind(t, a);
  if k = Types.TInt then result := 1
  elsif k = Types.TLong then result := 2
  elsif k = Types.TReal then result := 3
  elsif k = Types.TLongReal then result := 4
  else result := 0
  end;
  assert((result >= 0) & (result <= 4), 60);
  return result
end Rank;

(*@ purpose: Тип a -- integer или longint.
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    modifies: -
    example: IsInteger(t, Types.TInt) = true
*)
procedure IsInteger*(t: Types.Table; a: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  result := (Rank(t, a) = 1) or (Rank(t, a) = 2);
  return result
end IsInteger;

(*@ purpose: Тип a -- числовой: integer, longint, real или longreal.
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    modifies: -
    example: IsNumeric(t, Types.TReal) = true
*)
procedure IsNumeric*(t: Types.Table; a: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  result := Rank(t, a) > 0;
  return result
end IsNumeric;

(*@ purpose: Тип a -- real или longreal.
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    modifies: -
    example: IsReal(t, Types.TInt) = false
*)
procedure IsReal*(t: Types.Table; a: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  result := Rank(t, a) >= 3;
  return result
end IsReal;

(*@ purpose: Общий тип результата смешанной операции: больший из двух числовых; иначе NoType.
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t))
    post 60: (result = Types.NoType) or (result = a) or (result = b)
    modifies: -
    example: Common(t, Types.TInt, Types.TReal) = Types.TReal
*)
procedure Common*(t: Types.Table; a, b: integer): integer;
  var result: integer;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t)), 21);
  result := Types.NoType;
  if (Rank(t, a) > 0) & (Rank(t, b) > 0) then
    if Rank(t, a) >= Rank(t, b) then result := a else result := b end
  end;
  assert((result = Types.NoType) or (result = a) or (result = b), 60);
  return result
end Common;

(*@ purpose: Тип a -- массив знаков (открытый или нет).
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    modifies: -
    example: для array 8 of char результат true
*)
procedure IsCharArray*(t: Types.Table; a: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  result := (Types.Kind(t, a) = Types.KArray) & (Types.Kind(t, Types.Base(t, a)) = Types.TChar);
  return result
end IsCharArray;

(*@ purpose: Тип a -- линейный указатель или конец канала (линейное значение без частей).
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    modifies: -
    example: для linear pointer to R и client of P результат true, для pointer to R -- false
*)
procedure IsLinearPtr*(t: Types.Table; a: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  result := (Types.Kind(t, a) = Types.KPointer) & (Types.Len(t, a) = Types.Linear)
    or (Types.Kind(t, a) = Types.KEndpoint);
  return result
end IsLinearPtr;

(*@ purpose: Значение типа a (не глубже depth уровней вложенности) содержит линейный указатель
      или само им является; если plain -- содержит обычный указатель или процедуру (внутрь
      линейного указателя поиск не заходит).
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    pre 22: depth >= 0
    variant: depth
    modifies: -
    example: для record n: integer; next: Line end с plain = false результат true
*)
procedure Holds(t: Types.Table; a, depth: integer; plain: boolean): boolean;
  var result: boolean; k, i: integer;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  assert(depth >= 0, 22);
  k := Types.Kind(t, a);
  if IsLinearPtr(t, a) then result := ~plain
  elsif (k = Types.KPointer) or (k = Types.KProc) then result := plain
  elsif depth = 0 then result := true (* слишком глубоко: считаем, что содержит *)
  elsif k = Types.KArray then result := Holds(t, Types.Base(t, a), depth - 1, plain)
  elsif k = Types.KRecord then
    result := (Types.Base(t, a) # Types.NoType) & Holds(t, Types.Base(t, a), depth - 1, plain);
    i := 0;
    (*@ invariant -: поля 0 .. i - 1 учтены в result
        variant: Types.MemberCount(t, a) - i
    *)
    while ~result & (i < Types.MemberCount(t, a)) do
      result := Holds(t, Types.MemberType(t, a, i), depth - 1, plain); inc(i)
    end
  else result := false
  end;
  return result
end Holds;

(*@ purpose: Тип a линейный: линейный указатель либо запись или массив, содержащие его (X-3).
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    modifies: -
    example: для array 4 of Line результат true
*)
procedure IsLinear*(t: Types.Table; a: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  result := Holds(t, a, NestDepth, false);
  return result
end IsLinear;

(*@ purpose: Тип a -- линейная запись или линейный массив (их нельзя присвоить целиком,
      передать значением и сравнить, X-4).
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    modifies: -
    example: для array 4 of Line результат true, для Line -- false
*)
procedure IsLinearAggregate*(t: Types.Table; a: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  result := ~IsLinearPtr(t, a) & IsLinear(t, a);
  return result
end IsLinearAggregate;

(*@ purpose: Тип a переносим (X-2): основные типы, линейные указатели, записи и массивы
      переносимых типов; не переносимы обычный указатель и процедура.
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t))
    modifies: -
    example: для record len: integer; text: array 8 of char end результат true
*)
procedure Transferable*(t: Types.Table; a: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)), 21);
  result := ~Holds(t, a, NestDepth, true);
  return result
end Transferable;

(*@ purpose: Совпадение типов a и b с ограничением глубины сравнения: один и тот же тип, открытые
      массивы с совпадающими элементами или процедурные типы с совпадающими сигнатурами
      или концы каналов одной стороны одного контракта (закрытые массивы, записи и указатели
      совпадают только сами с собой, как в obc).
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t))
    pre 22: depth >= 0
    variant: depth
    modifies: -
    example: открытые массивы знаков, созданные отдельно, совпадают; array 8 of char -- нет
*)
procedure ^ SameD(t: Types.Table; a, b, depth: integer): boolean;

(*@ purpose: Совпадение процедурных типов a и b: результаты и параметры (тип и признак var).
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t))
    pre 22: (Types.Kind(t, a) = Types.KProc) & (Types.Kind(t, b) = Types.KProc)
    pre 23: depth >= 1
    variant: depth
    modifies: -
    example: два типа без параметров и результатов совпадают
*)
procedure SameProc(t: Types.Table; a, b, depth: integer): boolean;
  var result: boolean; k, n: integer;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t)), 21);
  assert((Types.Kind(t, a) = Types.KProc) & (Types.Kind(t, b) = Types.KProc), 22);
  assert(depth >= 1, 23);
  n := Types.MemberCount(t, a);
  result := (n = Types.MemberCount(t, b)) & ((Types.Base(t, a) = Types.NoType)
    = (Types.Base(t, b) = Types.NoType));
  if result & (Types.Base(t, a) # Types.NoType) then
    result := SameD(t, Types.Base(t, a), Types.Base(t, b), depth - 1)
  end;
  k := 0;
  (*@ invariant -: result -- параметры 0..k-1 совпадают, если результат совпал
      variant: n - k
  *)
  while result & (k < n) do
    result := (Types.MemberFlag(t, a, k) = Types.MemberFlag(t, b, k))
      & SameD(t, Types.MemberType(t, a, k), Types.MemberType(t, b, k), depth - 1);
    inc(k)
  end;
  return result
end SameProc;

procedure SameD(t: Types.Table; a, b, depth: integer): boolean;
  var result: boolean; k: integer;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t)), 21);
  assert(depth >= 0, 22);
  k := Types.Kind(t, a);
  if a = b then result := true
  elsif (depth = 0) or (k # Types.Kind(t, b)) then result := false
  elsif k = Types.KArray then
    result := (Types.Len(t, a) = Types.Open) & (Types.Len(t, b) = Types.Open)
      & SameD(t, Types.Base(t, a), Types.Base(t, b), depth - 1)
  elsif k = Types.KProc then result := SameProc(t, a, b, depth)
  elsif k = Types.KEndpoint then
    result := (Types.Base(t, a) = Types.Base(t, b)) & (Types.Len(t, a) = Types.Len(t, b))
  else result := false
  end;
  return result
end SameD;

(*@ purpose: Типы a и b совпадают.
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t))
    modifies: -
    example: Same(t, Types.TInt, Types.TInt) = true
*)
procedure Same*(t: Types.Table; a, b: integer): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t)), 21);
  result := SameD(t, a, b, MaxDepth);
  return result
end Same;

(*@ purpose: Значение типа src можно присвоить переменной типа dst; линейные запись и массив не
      присваиваются (X-4).
    pre 20: t # nil
    pre 21: (dst >= 1) & (dst < Types.Count(t)) & (src >= 1) & (src < Types.Count(t))
    modifies: -
    example: Assignable(t, Types.TReal, Types.TInt) = true, наоборот -- false
*)
procedure Assignable*(t: Types.Table; dst, src: integer): boolean;
  var result: boolean; kd, ks: integer;
begin
  assert(t # nil, 20);
  assert((dst >= 1) & (dst < Types.Count(t)) & (src >= 1) & (src < Types.Count(t)), 21);
  kd := Types.Kind(t, dst); ks := Types.Kind(t, src);
  if IsLinearAggregate(t, dst) then result := false (* X-4 *)
  elsif Same(t, dst, src) then result := true
  elsif (Rank(t, dst) > 0) & (Rank(t, src) > 0) then result := Rank(t, src) <= Rank(t, dst)
  elsif ks = Types.TNil then
    result := (kd = Types.KPointer) or (kd = Types.KProc) or (kd = Types.KEndpoint)
  elsif ks # Types.TString then result := false
  elsif kd = Types.TChar then result := Types.Len(t, src) = 1
  else result := IsCharArray(t, dst) & (Types.Len(t, dst) > Types.Len(t, src))
  end;
  return result
end Assignable;

(*@ purpose: Фактический аргумент типа actual подходит формальному параметру типа formal;
      isVar -- параметр var. Открытый массив принимает любой массив с тем же элементом
      (многомерный -- массив с тем же числом начальных размерностей), а параметр-значение типа
      array of char -- ещё и строку. Линейные запись и массив значением не передаются (X-4).
    pre 20: t # nil
    pre 21: (formal >= 1) & (formal < Types.Count(t)) & (actual >= 1) & (actual < Types.Count(t))
    modifies: -
    example: formal = array of char, actual = строка "ab", isVar = false -- true
*)
procedure ArgOK*(t: Types.Table; formal, actual: integer; isVar: boolean): boolean;
  var result: boolean; f, a: integer;
begin
  assert(t # nil, 20);
  assert((formal >= 1) & (formal < Types.Count(t)) & (actual >= 1)
    & (actual < Types.Count(t)), 21);
  if ~isVar & IsLinearAggregate(t, formal) then result := false (* X-4 *)
  elsif (Types.Kind(t, formal) = Types.KArray) & (Types.Len(t, formal) = Types.Open) then
    if Types.Kind(t, actual) = Types.KArray then
      f := formal; a := actual;
      (*@ invariant -: открытые размерности f сопоставлены размерностям a
          variant: f
      *)
      while (Types.Kind(t, f) = Types.KArray) & (Types.Len(t, f) = Types.Open)
          & (Types.Kind(t, a) = Types.KArray) do
        f := Types.Base(t, f); a := Types.Base(t, a)
      end;
      result := Same(t, f, a)
    else
      result := ~isVar & (Types.Kind(t, actual) = Types.TString) & IsCharArray(t, formal)
    end
  elsif isVar then result := Same(t, formal, actual)
  else result := Assignable(t, formal, actual)
  end;
  return result
end ArgOK;

(*@ purpose: Значения типов a и b можно сравнить: на равенство (ordered = false) или на порядок;
      записи и массивы (кроме массивов знаков) не сравниваются, линейный указатель и конец
      канала -- только с nil.
    pre 20: t # nil
    pre 21: (a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t))
    modifies: -
    example: Comparable(t, Types.TInt, Types.TReal, true) = true
*)
procedure Comparable*(t: Types.Table; a, b: integer; ordered: boolean): boolean;
  var result, sa, sb: boolean;
begin
  assert(t # nil, 20);
  assert((a >= 1) & (a < Types.Count(t)) & (b >= 1) & (b < Types.Count(t)), 21);
  sa := (Types.Kind(t, a) = Types.TString) or IsCharArray(t, a);
  sb := (Types.Kind(t, b) = Types.TString) or IsCharArray(t, b);
  if IsNumeric(t, a) & IsNumeric(t, b) then result := true
  elsif sa & sb then result := true
  elsif (Types.Kind(t, a) = Types.TChar) & (Types.Kind(t, b) = Types.TChar) then result := true
  elsif (Types.Kind(t, a) = Types.TChar) & (Types.Kind(t, b) = Types.TString) then
    result := Types.Len(t, b) = 1
  elsif (Types.Kind(t, a) = Types.TString) & (Types.Kind(t, b) = Types.TChar) then
    result := Types.Len(t, a) = 1
  elsif ordered then result := false
  elsif (Types.Kind(t, a) = Types.TBool) or (Types.Kind(t, a) = Types.TSet) then
    result := Same(t, a, b)
  elsif (Types.Kind(t, a) = Types.TNil) or (Types.Kind(t, b) = Types.TNil) then
    result := Assignable(t, a, b) or Assignable(t, b, a)
  elsif IsLinearPtr(t, a) then result := false (* X-5: только с nil *)
  elsif (Types.Kind(t, a) = Types.KPointer) or (Types.Kind(t, a) = Types.KProc) then
    result := Same(t, a, b)
  else result := false (* записи и массивы не сравниваются *)
  end;
  return result
end Comparable;

(*@ purpose: Сторона, шлющая сообщение типа ty в контракте ct: Types.MClient, Types.MServer или
      -1, если такого сообщения в контракте нет.
    pre 20: t # nil
    pre 21: (ct >= 1) & (ct < Types.Count(t)) & (Types.Kind(t, ct) = Types.KContract)
    post 60: (result >= -1) & (result <= Types.MServer)
    modifies: -
    example: для client GetReq и ty = GetReq результат Types.MClient
*)
procedure Sender*(t: Types.Table; ct, ty: integer): integer;
  var result, i, n: integer;
begin
  assert(t # nil, 20);
  assert((ct >= 1) & (ct < Types.Count(t)) & (Types.Kind(t, ct) = Types.KContract), 21);
  result := -1; i := 0; n := Types.MemberCount(t, ct);
  (*@ invariant -: среди сообщений 0 .. i - 1 найденное записано в result
      variant: n - i
  *)
  while (result < 0) & (i < n) & (Types.MemberFlag(t, ct, i) <= Types.MServer) do
    if Types.MemberType(t, ct, i) = ty then result := Types.MemberFlag(t, ct, i) end;
    inc(i)
  end;
  assert((result >= -1) & (result <= Types.MServer), 60);
  return result
end Sender;

end TypeRel.
