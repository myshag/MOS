(*@ module: ParseType
    kind: lib
    purpose: Разбор типов, групп имён с типом и формальных параметров Оберона-К в узлы дерева.
    note: Разбор останавливается на первой ошибке (PState.Failed). Группа имён с одним типом
      (a, b: T) даёт по узлу на имя; все они ссылаются на один и тот же узел типа, созданный
      раньше них. Расширение записи, метка экспорта минус и экспорт параметров не входят в
      подмножество и отвергаются. Процедуры цикла рекурсии Type, Group, FormalPars, ArrayType,
      RecordType, PointerType и ProcType объединены вариантом PState.Remaining(p): перед
      каждым повторным входом в одну и ту же процедуру потребляется хотя бы одна лексема.
*)
module ParseType;

import Ast, ParseExpr, PState, Scan;

const
  MaxNames* = 32;   (* наибольшее число имён в одной группе *)

(*@ purpose: Разобрать тип: имя, массив, запись, указатель или процедурный тип.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), result)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "array 10 of integer": NArrayType с длиной 10 и элементом integer
*)
procedure ^ Type*(p: PState.Parser): integer;

(*@ purpose: Разобрать группу "имя {, имя}: тип" и дописать по узлу вида kind на имя в конец
      списка (first, last); у NParam val = varFlag, у остальных val = 1 для имени со знаком *.
    pre 20: p # nil
    pre 21: (kind = Ast.NField) or (kind = Ast.NVarDecl) or (kind = Ast.NParam)
    pre 22: (varFlag = 0) or (varFlag = 1)
    pre 23: (first = Ast.NoNode) = (last = Ast.NoNode)
    pre 24: (last = Ast.NoNode) or Ast.IsNode(PState.Tree(p), last)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or Ast.IsNode(PState.Tree(p), last)
    post 62: (first = Ast.NoNode) = (last = Ast.NoNode)
    variant: PState.Remaining(p)
    modifies: p^, first, last, PState.Tree(p)^
    example: для текста "a*, b: T" и NVarDecl: узлы a (экспорт) и b с общим типом T
*)
procedure Group*(p: PState.Parser; kind, varFlag: integer; var first, last: integer);
  var oldPos, n, i, k, ty, node, val: integer;
    strs, lines, cols, exps: array MaxNames of integer;
begin
  assert(p # nil, 20);
  assert((kind = Ast.NField) or (kind = Ast.NVarDecl) or (kind = Ast.NParam), 21);
  assert((varFlag = 0) or (varFlag = 1), 22);
  assert((first = Ast.NoNode) = (last = Ast.NoNode), 23);
  assert((last = Ast.NoNode) or Ast.IsNode(PState.Tree(p), last), 24);
  oldPos := PState.Position(p);
  n := 0;
  (*@ invariant -: в массивах strs, lines, cols, exps разобраны n имён группы
      variant: PState.Remaining(p)
  *)
  repeat
    k := PState.Kind(p);
    if k # Scan.Ident then PState.Fail(p, "identifier expected")
    elsif n = MaxNames then PState.Fail(p, "too many names in one declaration")
    else
      strs[n] := PState.LexemeStr(p); lines[n] := PState.Line(p); cols[n] := PState.Col(p);
      exps[n] := 0;
      PState.Next(p);
      k := PState.Kind(p);
      if (k = Scan.Times) & (kind = Ast.NParam) then
        PState.Fail(p, "parameters cannot be exported")
      elsif k = Scan.Times then exps[n] := 1; PState.Next(p)
      elsif k = Scan.Minus then PState.Fail(p, "read-only export mark is not supported")
      end;
      inc(n)
    end
  until ~PState.Accept(p, Scan.Comma);
  PState.Expect(p, Scan.Colon, "colon expected");
  ty := Type(p);
  i := 0;
  (*@ invariant -: узлы для имён 0..i-1 дописаны в список
      variant: n - i
  *)
  while i < n do
    node := PState.Mk(p, kind, lines[i], cols[i]);
    if node # Ast.NoNode then
      if kind = Ast.NParam then val := varFlag else val := exps[i] end;
      Ast.SetStr(PState.Tree(p), node, strs[i]);
      Ast.SetVal(PState.Tree(p), node, val);
      Ast.SetChild(PState.Tree(p), node, 0, ty)
    end;
    PState.Link(p, first, last, node);
    inc(i)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), last), 61);
  assert((first = Ast.NoNode) = (last = Ast.NoNode), 62)
end Group;

(*@ purpose: Разобрать группу параметров с необязательным var и дописать её узлы в список.
    pre 20: p # nil
    modifies: p^, params, tail, PState.Tree(p)^
    example: для текста "var a, b: T" в список добавляются два NParam с val = 1
*)
procedure ParamGroup(p: PState.Parser; var params, tail: integer);
  var v: integer;
begin
  assert(p # nil, 20);
  v := 0;
  if PState.Accept(p, Scan.KwVar) then v := 1 end;
  Group(p, Ast.NParam, v, params, tail)
end ParamGroup;

(*@ purpose: Разобрать необязательные формальные параметры со скобками и тип результата;
      params -- список NParam, result -- имя типа результата; без скобок оба пусты.
    pre 20: p # nil
    post 60: (params = Ast.NoNode) or Ast.IsNode(PState.Tree(p), params)
    post 61: (result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result)
    post 62: (result = Ast.NoNode) or (params # Ast.NoNode) or PState.Failed(p)
      or (Ast.Kind(PState.Tree(p), result) = Ast.NIdent)
    variant: PState.Remaining(p)
    modifies: p^, params, result, PState.Tree(p)^
    example: для текста "(x: T): R": один NParam и результат R
*)
procedure FormalPars*(p: PState.Parser; var params, result: integer);
  var tail: integer;
begin
  assert(p # nil, 20);
  params := Ast.NoNode; result := Ast.NoNode; tail := Ast.NoNode;
  if PState.Accept(p, Scan.LParen) then
    if PState.Kind(p) # Scan.RParen then
      (*@ invariant -: params -- список уже разобранных параметров, tail -- его конец
          variant: PState.Remaining(p)
      *)
      repeat
        ParamGroup(p, params, tail)
      until ~PState.Accept(p, Scan.Semicolon)
    end;
    PState.Expect(p, Scan.RParen, "right parenthesis expected");
    if PState.Accept(p, Scan.Colon) then result := ParseExpr.Qualident(p) end
  end;
  assert((params = Ast.NoNode) or Ast.IsNode(PState.Tree(p), params), 60);
  assert((result = Ast.NoNode) or Ast.IsNode(PState.Tree(p), result), 61);
  assert((result = Ast.NoNode) or (params # Ast.NoNode) or PState.Failed(p)
    or (Ast.Kind(PState.Tree(p), result) = Ast.NIdent), 62)
end FormalPars;

(*@ purpose: Разобрать тип массива: array [длины] of тип.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwArray)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NArrayType)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "array of char": открытый массив без длин
*)
procedure ArrayType(p: PState.Parser): integer;
  var result, oldPos, line, col, lens, elem: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwArray), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  lens := Ast.NoNode;
  if PState.Kind(p) # Scan.KwOf then lens := ParseExpr.ExprList(p) end;
  PState.Expect(p, Scan.KwOf, "of expected");
  elem := Type(p);
  result := PState.Mk(p, Ast.NArrayType, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, lens);
    Ast.SetChild(PState.Tree(p), result, 1, elem)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NArrayType), 61);
  return result
end ArrayType;

(*@ purpose: Разобрать тип записи: record [поля] end; расширение записи отвергается.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwRecord)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NRecordType)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "record x, y: integer end": два NField с общим типом
*)
procedure RecordType(p: PState.Parser): integer;
  var result, oldPos, line, col, first, last: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwRecord), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  first := Ast.NoNode; last := Ast.NoNode;
  if PState.Kind(p) = Scan.LParen then
    PState.Fail(p, "record extension is not supported")
  end;
  (*@ invariant -: first и last -- начало и конец списка уже разобранных полей
      variant: PState.Remaining(p)
  *)
  repeat
    if PState.Kind(p) = Scan.Ident then Group(p, Ast.NField, 0, first, last) end
  until ~PState.Accept(p, Scan.Semicolon);
  PState.Expect(p, Scan.KwEnd, "end expected");
  result := PState.Mk(p, Ast.NRecordType, line, col);
  if result # Ast.NoNode then Ast.SetChild(PState.Tree(p), result, 0, first) end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NRecordType), 61);
  return result
end RecordType;

(*@ purpose: Разобрать тип указателя: [linear] pointer to тип.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwPointer)
      or (PState.Kind(p) = Scan.KwLinear)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NPointerType)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "linear pointer to T": NPointerType с базой T и val = 1
*)
procedure PointerType(p: PState.Parser): integer;
  var result, oldPos, line, col, base: integer; isLinear: boolean;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwPointer)
    or (PState.Kind(p) = Scan.KwLinear), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  isLinear := PState.Kind(p) = Scan.KwLinear;
  if isLinear then PState.Next(p); PState.Expect(p, Scan.KwPointer, "pointer expected")
  else PState.Next(p)
  end;
  PState.Expect(p, Scan.KwTo, "to expected");
  base := Type(p);
  result := PState.Mk(p, Ast.NPointerType, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, base);
    if isLinear then Ast.SetVal(PState.Tree(p), result, 1) end
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NPointerType), 61);
  return result
end PointerType;

(*@ purpose: Разобрать процедурный тип: procedure [формальные параметры].
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwProcedure)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NProcType)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "procedure (x: T): R": NProcType с параметром и результатом
*)
procedure ProcType(p: PState.Parser): integer;
  var result, oldPos, line, col, params, res: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwProcedure), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  FormalPars(p, params, res);
  result := PState.Mk(p, Ast.NProcType, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, params);
    Ast.SetChild(PState.Tree(p), result, 1, res)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NProcType), 61);
  return result
end ProcType;

(*@ purpose: Разобрать сообщения контракта одной стороны: (client | server) имена типов через
      запятую; каждое имя -- узел NMessage, добавляется в список first .. last.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwClient)
      or (PState.Kind(p) = Scan.KwServer)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^, first, last
    example: для текста "client A, B": два узла NMessage с val 0
*)
procedure Messages(p: PState.Parser; var first, last: integer);
  var oldPos, side, line, col, m, ty: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwClient)
    or (PState.Kind(p) = Scan.KwServer), 21);
  oldPos := PState.Position(p);
  side := 0;
  if PState.Kind(p) = Scan.KwServer then side := 1 end;
  PState.Next(p);
  (*@ invariant -: first .. last -- разобранные сообщения
      variant: PState.Remaining(p)
  *)
  repeat
    line := PState.Line(p); col := PState.Col(p);
    ty := ParseExpr.Qualident(p);
    m := PState.Mk(p, Ast.NMessage, line, col);
    if m # Ast.NoNode then
      Ast.SetVal(PState.Tree(p), m, side); Ast.SetChild(PState.Tree(p), m, 0, ty)
    end;
    PState.Link(p, first, last, m)
  until PState.Failed(p) or ~PState.Accept(p, Scan.Comma);
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60)
end Messages;

(*@ purpose: Разобрать состояние контракта: [rest] имя ":" переходы "Тип -> Состояние"
      через запятую.
    pre 20: p # nil
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NState)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "rest Ready: Req -> Busy": NState с val 1 и одним переходом
*)
procedure State(p: PState.Parser): integer;
  var result, oldPos, line, col, name, first, last, tr, ty, target, tline, tcol: integer;
    isRest: boolean;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  isRest := PState.Accept(p, Scan.KwRest);
  name := Ast.NoStr;
  if PState.Kind(p) = Scan.Ident then name := PState.LexemeStr(p) end;
  PState.Expect(p, Scan.Ident, "state name expected");
  PState.Expect(p, Scan.Colon, "colon expected");
  first := Ast.NoNode; last := Ast.NoNode;
  (*@ invariant -: first .. last -- разобранные переходы
      variant: PState.Remaining(p)
  *)
  repeat
    tline := PState.Line(p); tcol := PState.Col(p);
    ty := ParseExpr.Qualident(p);
    PState.Expect(p, Scan.Arrow, "-> expected");
    target := Ast.NoStr;
    if PState.Kind(p) = Scan.Ident then target := PState.LexemeStr(p) end;
    PState.Expect(p, Scan.Ident, "state name expected");
    tr := PState.Mk(p, Ast.NTransition, tline, tcol);
    if tr # Ast.NoNode then
      Ast.SetChild(PState.Tree(p), tr, 0, ty); Ast.SetStr(PState.Tree(p), tr, target)
    end;
    PState.Link(p, first, last, tr)
  until PState.Failed(p) or ~PState.Accept(p, Scan.Comma);
  result := PState.Mk(p, Ast.NState, line, col);
  if result # Ast.NoNode then
    Ast.SetStr(PState.Tree(p), result, name); Ast.SetChild(PState.Tree(p), result, 0, first);
    if isRest then Ast.SetVal(PState.Tree(p), result, 1) end
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NState), 61);
  return result
end State;

(*@ purpose: Разобрать контракт: contract сообщения ";" ... состояния через ";" end.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwContract)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NContractType)
    variant: PState.Remaining(p)
    modifies: p^, PState.Tree(p)^
    example: для текста "contract client A; server B; rest S: A -> T; T: B -> S end"
*)
procedure ContractType(p: PState.Parser): integer;
  var result, oldPos, line, col, msgs, mlast, states, slast: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwContract), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  PState.Next(p);
  msgs := Ast.NoNode; mlast := Ast.NoNode; states := Ast.NoNode; slast := Ast.NoNode;
  (*@ invariant -: msgs .. mlast -- разобранные сообщения
      variant: PState.Remaining(p)
  *)
  while ~PState.Failed(p)
      & ((PState.Kind(p) = Scan.KwClient) or (PState.Kind(p) = Scan.KwServer)) do
    Messages(p, msgs, mlast); PState.Expect(p, Scan.Semicolon, "semicolon expected")
  end;
  (*@ invariant -: states .. slast -- разобранные состояния
      variant: PState.Remaining(p)
  *)
  repeat
    if PState.Kind(p) # Scan.KwEnd then PState.Link(p, states, slast, State(p)) end
  until PState.Failed(p) or ~PState.Accept(p, Scan.Semicolon);
  PState.Expect(p, Scan.KwEnd, "end expected");
  result := PState.Mk(p, Ast.NContractType, line, col);
  if result # Ast.NoNode then
    Ast.SetChild(PState.Tree(p), result, 0, msgs); Ast.SetChild(PState.Tree(p), result, 1, states)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NContractType), 61);
  return result
end ContractType;

(*@ purpose: Разобрать тип конца канала: (client | server) of контракт.
    pre 20: p # nil
    pre 21: PState.Failed(p) or (PState.Kind(p) = Scan.KwClient)
      or (PState.Kind(p) = Scan.KwServer)
    old oldPos: PState.Position(p)
    post 60: PState.Failed(p) or (PState.Position(p) > oldPos)
    post 61: PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NEndpointType)
    modifies: p^, PState.Tree(p)^
    example: для текста "server of Store.Proto": NEndpointType с val 1
*)
procedure EndpointType(p: PState.Parser): integer;
  var result, oldPos, line, col, side, c: integer;
begin
  assert(p # nil, 20);
  assert(PState.Failed(p) or (PState.Kind(p) = Scan.KwClient)
    or (PState.Kind(p) = Scan.KwServer), 21);
  oldPos := PState.Position(p);
  line := PState.Line(p); col := PState.Col(p);
  side := 0;
  if PState.Kind(p) = Scan.KwServer then side := 1 end;
  PState.Next(p);
  PState.Expect(p, Scan.KwOf, "of expected");
  c := ParseExpr.Qualident(p);
  result := PState.Mk(p, Ast.NEndpointType, line, col);
  if result # Ast.NoNode then
    Ast.SetVal(PState.Tree(p), result, side); Ast.SetChild(PState.Tree(p), result, 0, c)
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or (Ast.Kind(PState.Tree(p), result) = Ast.NEndpointType), 61);
  return result
end EndpointType;

procedure Type*(p: PState.Parser): integer;
  var result, oldPos, k: integer;
begin
  assert(p # nil, 20);
  oldPos := PState.Position(p);
  k := PState.Kind(p); result := Ast.NoNode;
  if k = Scan.Ident then result := ParseExpr.Qualident(p)
  elsif k = Scan.KwArray then result := ArrayType(p)
  elsif k = Scan.KwRecord then result := RecordType(p)
  elsif (k = Scan.KwPointer) or (k = Scan.KwLinear) then result := PointerType(p)
  elsif k = Scan.KwProcedure then result := ProcType(p)
  elsif k = Scan.KwContract then result := ContractType(p)
  elsif (k = Scan.KwClient) or (k = Scan.KwServer) then result := EndpointType(p)
  else PState.Fail(p, "type expected")
  end;
  assert(PState.Failed(p) or (PState.Position(p) > oldPos), 60);
  assert(PState.Failed(p) or Ast.IsNode(PState.Tree(p), result), 61);
  return result
end Type;

end ParseType.
