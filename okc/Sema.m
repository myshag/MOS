(*@ module: Sema
    kind: adt
    purpose: Семантическая проверка программы из нескольких модулей: стандартные интерфейсы,
      порядок проверки по импорту, общий реестр модулей.
    invariant 100: Valid
    note: Единицы проверяются так, чтобы импортируемые модули были проверены раньше. Единица,
      импортирующая модуль с ошибкой разбора или пропущенный, пропускается молча; единицы,
      оставшиеся непроверенными (цикл импорта), получают ошибку "cyclic import". Ошибки
      стандартных интерфейсов пишутся в отдельный список (StdErrors) и означают ошибку okc.
*)
module Sema;

import CheckCtx, Diag, ModKind, StdText, Symbols, Unit;

const
  MaxUnits* = 256;    (* наибольшее число единиц вместе со стандартными *)
  NameLen = 64;
  (* состояния единицы *)
  Pending = 0; Checked = 1; Skipped = 2;
  (* готовность единицы к проверке *)
  Wait = 0; Ready = 1; Skip = 2;

type
  Name = array NameLen of char;
  Sema* = pointer to SemaDesc;
  SemaDesc = record
    count: integer;
    units: array MaxUnits of Unit.Unit;
    diags: array MaxUnits of Diag.List;
    names: array MaxUnits of Name;
    state: array MaxUnits of integer;
    order: array MaxUnits of integer;   (* номера проверенных единиц в порядке проверки *)
    own: array StdText.Count of boolean;  (* стандартный интерфейс заменён модулем программы *)
    norder: integer;
    std: Diag.List;
    done: boolean
  end;

(*@ purpose: Инвариант типа: число единиц в границах, список ошибок стандартных модулей есть.
    modifies: -
*)
procedure Valid(s: Sema): boolean;
begin
  return (s # nil) & (s.count >= StdText.Count) & (s.count <= MaxUnits) & (s.std # nil)
end Valid;

(*@ purpose: Добавить единицу u с диагностиками d.
    pre 20: (s # nil) & (s.count < MaxUnits)
    pre 21: (u # nil) & (d # nil)
    modifies: s^
    example: Put(s, Unit.Parse(text), d)
*)
procedure Put(s: Sema; u: Unit.Unit; d: Diag.List);
begin
  assert((s # nil) & (s.count < MaxUnits), 20);
  assert((u # nil) & (d # nil), 21);
  s.units[s.count] := u; s.diags[s.count] := d;
  Unit.GetName(u, s.names[s.count]);
  if Unit.Failed(u) then s.state[s.count] := Skipped else s.state[s.count] := Pending end;
  inc(s.count)
end Put;

(*@ purpose: Новая проверка с уже добавленными стандартными интерфейсами.
    post 60: Valid(result)
    modifies: -
    example: s := New(); Add(s, text, d); Run(s)
*)
procedure New*(): Sema;
  var result: Sema; i: integer; buf: array StdText.MaxText of char;
begin
  new(result);
  result.count := 0; result.std := Diag.New(); result.done := false; result.norder := 0;
  for i := 0 to StdText.Count - 1 do
    StdText.Get(i, buf);
    Put(result, Unit.Parse(buf), result.std); result.own[i] := false
  end;
  assert(Valid(result), 60);
  return result
end New;

(*@ purpose: Есть место для ещё одной единицы.
    pre 20: Valid(s)
    modifies: -
    example: CanAdd(New()) = true
*)
procedure CanAdd*(s: Sema): boolean;
  var result: boolean;
begin
  assert(Valid(s), 20);
  result := ~s.done & (s.count < MaxUnits);
  return result
end CanAdd;


(*@ purpose: Номер единицы с именем name или -1.
    pre 20: Valid(s)
    modifies: -
    example: Find(New(), "Out") = 0
*)
procedure Find(s: Sema; name: array of char): integer;
  var result, i: integer;
begin
  assert(Valid(s), 20);
  result := -1; i := 0;
  (*@ invariant -: у единиц 0..i-1 другое имя или result # -1
      variant: s.count - i
  *)
  while (result < 0) & (i < s.count) do
    if (s.names[i] = name) & (name # "") then result := i end;
    inc(i)
  end;
  return result
end Find;

(*@ purpose: Добавить модуль с текстом text; ошибки его проверки будут записаны в d. Модуль с
      ошибкой разбора не проверяется (ошибку разбора сообщает линтер). Модуль с именем
      стандартного модуля заменяет его интерфейс: так стандартные модули, написанные на
      Обероне-К, входят в программу.
    pre 20: Valid(s) & CanAdd(s)
    pre 21: d # nil
    modifies: s^
    example: Add(s, текст модуля Strings, d) -- вместо интерфейса Strings
*)
procedure Add*(s: Sema; text: array of char; d: Diag.List);
  var u: Unit.Unit; j: integer; name: Name;
begin
  assert(Valid(s) & CanAdd(s), 20);
  assert(d # nil, 21);
  u := Unit.Parse(text);
  Unit.GetName(u, name);
  j := Find(s, name);
  if (j >= 0) & (j < StdText.Count) & ~Unit.Failed(u) & ~s.own[j] then
    s.units[j] := u; s.diags[j] := d; s.own[j] := true
  else Put(s, u, d)
  end
end Add;

(*@ purpose: Готовность единицы i: Ready -- все импортируемые единицы проверены или не найдены
      (о них сообщит проверка), Skip -- одна из них пропущена, Wait -- одна ещё не проверена.
    pre 20: Valid(s)
    pre 21: (i >= 0) & (i < s.count) & (s.state[i] = Pending)
    modifies: -
    example: модуль без импорта готов
*)
procedure Status(s: Sema; i: integer): integer;
  var result, k, j: integer; name: Name;
begin
  assert(Valid(s), 20);
  assert((i >= 0) & (i < s.count) & (s.state[i] = Pending), 21);
  result := Ready; k := 0;
  (*@ invariant -: result учитывает импорты 0..k-1
      variant: Unit.ImportCount(s.units[i]) - k
  *)
  while (result # Skip) & (k < Unit.ImportCount(s.units[i])) do
    Unit.GetImport(s.units[i], k, name);
    j := Find(s, name);
    if j < 0 then (* неизвестный модуль: сообщит проверка *)
    elsif s.state[j] = Skipped then result := Skip
    elsif s.state[j] = Pending then result := Wait
    end;
    inc(k)
  end;
  return result
end Status;

(*@ purpose: Один проход: проверить или пропустить все готовые единицы, кроме последней
      (корня программы), если root ложно; progress -- было ли изменение.
    pre 20: Valid(s)
    pre 21: proto # nil
    modifies: s^, proto.syms^, proto.types^, proto.names^, progress
    example: при единицах A и B (B импортирует A) первый проход с root проверяет обе
*)
procedure Pass(s: Sema; proto: CheckCtx.Ctx; registry: integer; root: boolean;
    var progress: boolean);
  var i, st: integer;
begin
  assert(Valid(s), 20);
  assert(proto # nil, 21);
  progress := false;
  for i := 0 to s.count - 1 do
    if (s.state[i] = Pending) & (root or (i < s.count - 1)) then st := Status(s, i)
    else st := Wait
    end;
    if st = Ready then
      Unit.Check(s.units[i], proto, registry, s.diags[i]);
      s.state[i] := Checked; progress := true;
      s.order[s.norder] := i; inc(s.norder)
    elsif st = Skip then s.state[i] := Skipped; progress := true
    end
  end
end Pass;

(*@ purpose: Число непроверенных единиц.
    pre 20: Valid(s)
    post 60: (result >= 0) & (result <= s.count)
    modifies: -
*)
procedure PendingCount(s: Sema): integer;
  var result, i: integer;
begin
  assert(Valid(s), 20);
  result := 0;
  for i := 0 to s.count - 1 do
    if s.state[i] = Pending then inc(result) end
  end;
  assert((result >= 0) & (result <= s.count), 60);
  return result
end PendingCount;

(*@ purpose: Проверить все единицы в порядке импорта; последняя (корень программы) -- после
      всех остальных, чтобы её тело выполнялось последним (тела модулей ядра -- раньше
      программы, даже если она их не импортирует).
    pre 20: Valid(s) & ~s.done
    post 60: PendingCount(s) = 0
    modifies: s^
    example: после Run ошибки каждого модуля -- в его списке d
*)
procedure Run*(s: Sema);
  var proto: CheckCtx.Ctx; registry, i: integer; progress: boolean;
begin
  assert(Valid(s) & ~s.done, 20);
  s.done := true;
  proto := CheckCtx.Fresh();
  registry := Symbols.NewScope(proto.syms, Symbols.Universe);
  (*@ invariant -: проверенные единицы видят в реестре все импортируемые ими проверенные
      variant: PendingCount(s)
  *)
  repeat Pass(s, proto, registry, false, progress) until ~progress;
  (*@ invariant -: то же, и корень проверен, как только готов
      variant: PendingCount(s)
  *)
  repeat Pass(s, proto, registry, true, progress) until ~progress;
  for i := 0 to s.count - 1 do
    if s.state[i] = Pending then
      Unit.Fail(s.units[i], s.diags[i], "cyclic import"); s.state[i] := Skipped
    end
  end;
  assert(PendingCount(s) = 0, 60)
end Run;

(*@ purpose: Число проверенных единиц (вместе со стандартными).
    pre 20: Valid(s)
    post 60: (result >= 0) & (result <= s.count)
    modifies: -
    example: после Run программы из двух модулей без ошибок -- StdText.Count + 2
*)
procedure OrderCount*(s: Sema): integer;
  var result: integer;
begin
  assert(Valid(s), 20);
  result := s.norder;
  assert((result >= 0) & (result <= s.count), 60);
  return result
end OrderCount;

(*@ purpose: k-я проверенная единица в порядке проверки (импортируемые -- раньше).
    pre 20: Valid(s)
    pre 21: (k >= 0) & (k < OrderCount(s))
    post 60: Unit.Checked(result)
    modifies: -
    example: Ordered(s, 0) -- первая проверенная единица
*)
procedure Ordered*(s: Sema; k: integer): Unit.Unit;
  var result: Unit.Unit;
begin
  assert(Valid(s), 20);
  assert((k >= 0) & (k < OrderCount(s)), 21);
  result := s.units[s.order[k]];
  assert(Unit.Checked(result), 60);
  return result
end Ordered;

(*@ purpose: k-я проверенная единица -- стандартный интерфейс (не генерируется, реализован в
      рантайме).
    pre 20: Valid(s)
    pre 21: (k >= 0) & (k < OrderCount(s))
    modifies: -
    example: IsStd(s, k) для модуля Out -- истина
*)
procedure IsStd*(s: Sema; k: integer): boolean;
  var result: boolean;
begin
  assert(Valid(s), 20);
  assert((k >= 0) & (k < OrderCount(s)), 21);
  result := s.order[k] < StdText.Count;
  if result then result := ~s.own[s.order[k]] end;
  return result
end IsStd;

(*@ purpose: k-я проверенная единица -- сервис (kind: service, PROCESSES.md, раздел 6).
    pre 20: Valid(s)
    pre 21: (k >= 0) & (k < OrderCount(s))
    modifies: -
    example: IsService(s, k) для модуля Store -- истина
*)
procedure IsService*(s: Sema; k: integer): boolean;
  var result: boolean; u: Unit.Unit; c: CheckCtx.Ctx;
begin
  assert(Valid(s), 20);
  assert((k >= 0) & (k < OrderCount(s)), 21);
  u := s.units[s.order[k]]; c := Unit.Ctx(u);
  result := ~IsStd(s, k) & ModKind.IsService(c.tree, Unit.Root(u));
  return result
end IsService;

(*@ purpose: k-я проверенная единица -- манифест развёртывания (kind: deploy).
    pre 20: Valid(s)
    pre 21: (k >= 0) & (k < OrderCount(s))
    modifies: -
    example: IsDeploy(s, k) для манифеста Shop -- истина
*)
procedure IsDeploy*(s: Sema; k: integer): boolean;
  var result: boolean; u: Unit.Unit; c: CheckCtx.Ctx;
begin
  assert(Valid(s), 20);
  assert((k >= 0) & (k < OrderCount(s)), 21);
  u := s.units[s.order[k]]; c := Unit.Ctx(u);
  result := ~IsStd(s, k) & ModKind.IsDeploy(c.tree, Unit.Root(u));
  return result
end IsDeploy;

(*@ purpose: Число ошибок в стандартных интерфейсах (не 0 -- ошибка okc).
    pre 20: Valid(s)
    post 60: result >= 0
    modifies: -
    example: StdErrors(s) = 0 после Run
*)
procedure StdErrors*(s: Sema): integer;
  var result, i: integer;
begin
  assert(Valid(s), 20);
  result := Diag.Errors(s.std);
  for i := 0 to StdText.Count - 1 do
    if Unit.Failed(s.units[i]) & ~s.own[i] then inc(result) end
  end;
  assert(result >= 0, 60);
  return result
end StdErrors;

(*@ purpose: Текст k-й диагностики стандартных интерфейсов в text.
    pre 20: Valid(s)
    pre 21: (k >= 0) & (k < Diag.Count(s.std))
    modifies: text
*)
procedure StdDiag*(s: Sema; k: integer; var text: array of char);
begin
  assert(Valid(s), 20);
  assert((k >= 0) & (k < Diag.Count(s.std)), 21);
  Diag.GetText(s.std, k, text)
end StdDiag;

end Sema.
