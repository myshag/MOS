(*@ module: LintTask
    kind: lib
    purpose: Проверка правил задач и каналов по дереву: K-16 и K-17 (PROCESSES.md, раздел 4.6).
    note: K-16: блокирующие операции (send, receive, connect, accept, select) встречаются только
      в модулях видов main, task, io, service, test (и в модуле без известного вида). K-17:
      процедура, выполняющая операции каналов (также channel и closed) или spawn, указывает в
      modifies цель io. Операции узнаются по имени: lint не знает типов, а имена встроенных
      не переопределяются (L-16). Узлы тела процедуры -- узлы с номерами между предыдущим
      описанием списка и узлом процедуры (дерево строится снизу вверх).
*)
module LintTask;

import Annot, Ast, Diag, LintContract;

const
  NameBuf = 16;   (* имена операций короче *)

(*@ purpose: Узел n -- вызов встроенной с простым именем, одним из blocking (send, receive,
      connect, accept) или, если all, ещё channel и closed.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    modifies: -
    example: для вызова send(c, m) результат true
*)
procedure IsOp(t: Ast.Tree; n: integer; all: boolean): boolean;
  var result: boolean; c, k: integer; s: array NameBuf of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  result := false;
  if (Ast.Kind(t, n) = Ast.NCall) or (Ast.Kind(t, n) = Ast.NCallStmt) then
    c := Ast.Child(t, n, 0);
    if (c # Ast.NoNode) & (Ast.Kind(t, c) = Ast.NIdent) & (Ast.Child(t, c, 0) = Ast.NoNode) then
      k := Ast.Str(t, c);
      if (k >= 0) & (Ast.StringLength(t, k) < len(s)) then
        Ast.GetString(t, k, s);
        result := (s = "send") or (s = "receive") or (s = "connect") or (s = "accept")
          or all & ((s = "channel") or (s = "closed"))
      end
    end
  end;
  return result
end IsOp;

(*@ purpose: Узел n -- блокирующая операция (K-16): select или send, receive, connect, accept.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, n)
    modifies: -
    example: для оператора select результат true
*)
procedure IsBlocking(t: Ast.Tree; n: integer): boolean;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, n), 21);
  return (Ast.Kind(t, n) = Ast.NSelectStmt) or IsOp(t, n, false)
end IsBlocking;

(*@ purpose: Текст s (список целей modifies через запятую) содержит цель io.
    modifies: -
    example: HasIo("d^, io") = true, HasIo("ioCount") = false
*)
procedure HasIo(s: array of char): boolean;
  var result: boolean; i: integer;
begin
  result := false; i := 0;
  (*@ invariant -: result -- среди целей до позиции i есть io
      variant: len(s) - i
  *)
  while ~result & (i + 1 < len(s)) & (s[i] # 0X) do
    result := ((i = 0) or (s[i - 1] = " ") or (s[i - 1] = ",")) & (s[i] = "i") & (s[i + 1] = "o")
      & ((i + 2 = len(s)) or (s[i + 2] = 0X) or (s[i + 2] = ",") or (s[i + 2] = " "));
    inc(i)
  end;
  return result
end HasIo;

(*@ purpose: Проверить K-17 для процедуры proc с аннотацией ann; её узлы -- с номерами от
      lo + 1 до proc - 1.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl) & (lo >= 0) & (lo < proc)
    pre 22: Ast.IsNode(t, ann) & (Ast.Kind(t, ann) = Ast.NAnnot)
    modifies: d^
    example: процедура с send(c, m) и modifies: - даёт ошибку K-17
*)
procedure CheckProc(t: Ast.Tree; lo, proc, ann: integer; d: Diag.List);
  var n, i: integer; found: boolean; a: Annot.Annotation; s: array LintContract.Buf of char;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl) & (lo >= 0) & (lo < proc), 21);
  assert(Ast.IsNode(t, ann) & (Ast.Kind(t, ann) = Ast.NAnnot), 22);
  n := lo + 1; found := false;
  (*@ invariant -: found -- среди узлов lo + 1 .. n - 1 есть операция каналов или spawn
      variant: proc - n
  *)
  while ~found & (n < proc) do
    found := IsBlocking(t, n) or IsOp(t, n, true) or (Ast.Kind(t, n) = Ast.NSpawn);
    inc(n)
  end;
  if found then
    a := LintContract.ParseAnnot(t, ann, Diag.New());
    i := Annot.Find(a, Annot.KModifies, 0);
    s[0] := 0X;
    if (i >= 0) & (Annot.TextLength(a, i) < len(s)) then Annot.GetText(a, i, s) end;
    if ~HasIo(s) then
      Diag.Add(d, Diag.Error, Ast.Line(t, proc), Ast.Col(t, proc),
        "K-17: procedure with channel operations must list io in modifies")
    end
  end
end CheckProc;

(*@ purpose: Проверить K-16 и K-17 для модуля с корнем root вида kind (пустая строка -- вид
      неизвестен).
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: select в модуле kind lib даёт ошибку K-16
*)
procedure Check*(t: Ast.Tree; root: integer; kind: array of char; d: Diag.List);
  var n, prev, ann: integer; blocking: boolean;
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  blocking := (kind = "") or (kind = "main") or (kind = "task") or (kind = "io")
    or (kind = "service") or (kind = "test");
  n := 1;
  (*@ invariant -: K-16 проверено для узлов с номерами меньше n
      variant: Ast.Count(t) - n
  *)
  while ~blocking & (n < Ast.Count(t)) do
    if IsBlocking(t, n) then
      Diag.Add(d, Diag.Error, Ast.Line(t, n), Ast.Col(t, n),
        "K-16: blocking operation in a module of this kind")
    end;
    inc(n)
  end;
  prev := Ast.NoNode; n := Ast.Child(t, root, 1);
  (*@ invariant -: K-17 проверено для процедур списка до n
      variant: Ast.Count(t) - n
  *)
  while n # Ast.NoNode do
    if (Ast.Kind(t, n) = Ast.NProcDecl) & (prev # Ast.NoNode) then
      if Ast.Kind(t, prev) = Ast.NAnnot then ann := prev
      else ann := LintContract.ForwardAnn(t, Ast.Child(t, root, 1), n)
      end;
      if ann # Ast.NoNode then CheckProc(t, prev, n, ann, d) end
    end;
    prev := n; n := Ast.Next(t, n)
  end
end Check;

end LintTask.
