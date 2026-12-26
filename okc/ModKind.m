(*@ module: ModKind
    kind: lib
    purpose: Вид модуля (клауза kind заголовка) для проверки и генерации: сервис в программе
      клиента -- заглушка, в корне -- сервер (PROCESSES.md, раздел 6); модуль system и
      клаузы symbol и interrupt его процедур (docs/KERNEL.md); имя сервиса из клаузы path (V-15).
    note: Ошибки заголовка здесь не сообщаются: их находит линтер (M-1).
*)
module ModKind;

import Annot, Ast, Diag, Scan;

(*@ purpose: Вид модуля с корнем root из клаузы kind его заголовка; "" -- если её нет.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: kind
    example: для заголовка с kind: service -- "service"
*)
procedure Get*(t: Ast.Tree; root: integer; var kind: array of char);
  var h, i: integer; a: Annot.Annotation; d: Diag.List; text: array Scan.MaxLexeme of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  kind[0] := 0X;
  h := Ast.Child(t, root, 3);
  if (h # Ast.NoNode) & (Ast.Kind(t, h) = Ast.NAnnot)
      & (Ast.StringLength(t, Ast.Str(t, h)) < len(text)) then
    Ast.GetString(t, Ast.Str(t, h), text);
    d := Diag.New();
    a := Annot.Parse(text, Ast.Line(t, h), Ast.Col(t, h) + 3, d);
    i := Annot.Find(a, Annot.KKind, 0);
    if (i >= 0) & (Annot.TextLength(a, i) < len(kind)) then Annot.GetText(a, i, kind) end
  end
end Get;

(*@ purpose: Имя сервиса из клаузы path заголовка модуля root (V-15: "/dev/net" и т. п.);
      ложь -- клаузы нет или текст не помещается в path.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: path
    example: для заголовка с path: /dev/net -- истина, path = "/dev/net"
*)
procedure Path*(t: Ast.Tree; root: integer; var path: array of char): boolean;
  var result: boolean; h, i: integer; a: Annot.Annotation; text: array Scan.MaxLexeme of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  result := false; path[0] := 0X;
  h := Ast.Child(t, root, 3);
  if (h # Ast.NoNode) & (Ast.Kind(t, h) = Ast.NAnnot)
      & (Ast.StringLength(t, Ast.Str(t, h)) < len(text)) then
    Ast.GetString(t, Ast.Str(t, h), text);
    a := Annot.Parse(text, Ast.Line(t, h), Ast.Col(t, h) + 3, Diag.New());
    i := Annot.Find(a, Annot.KPath, 0);
    if (i >= 0) & (Annot.TextLength(a, i) < len(path)) then
      Annot.GetText(a, i, path); result := true
    end
  end;
  return result
end Path;

(*@ purpose: Модуль с корнем root -- сервис (kind: service).
    pre 20: t # nil
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: -
    example: для модуля Store из PROCESSES.md, раздел 6 -- true
*)
procedure IsService*(t: Ast.Tree; root: integer): boolean;
  var result: boolean; kind: array 16 of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  Get(t, root, kind);
  result := kind = "service";
  return result
end IsService;

(*@ purpose: Модуль root -- манифест развёртывания (kind: deploy, PROCESSES.md, раздел 8).
    pre 20: t # nil
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: -
    example: IsDeploy(t, root) для манифеста Shop -- истина
*)
procedure IsDeploy*(t: Ast.Tree; root: integer): boolean;
  var result: boolean; kind: array 16 of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  Get(t, root, kind);
  result := kind = "deploy";
  return result
end IsDeploy;

(*@ purpose: Модуль root -- низкого уровня (kind: system, docs/KERNEL.md, Y-1).
    pre 20: t # nil
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: -
    example: IsSystem(t, root) для модуля ядра KTrap -- истина
*)
procedure IsSystem*(t: Ast.Tree; root: integer): boolean;
  var result: boolean; kind: array 16 of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  Get(t, root, kind);
  result := kind = "system";
  return result
end IsSystem;

(*@ purpose: Текст клаузы вида kind аннотации процедуры proc: аннотация -- описание списка first
      прямо перед proc. Ложь, если клаузы нет.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    pre 22: (first = Ast.NoNode) or Ast.IsNode(t, first)
    pre 23: (kind >= 1) & (kind <= Annot.MaxKind)
    modifies: text
    example: перед procedure Trap аннотация с symbol: okc_trap -- истина, text = "okc_trap"
*)
procedure Clause(t: Ast.Tree; first, proc, kind: integer; var text: array of char): boolean;
  var result: boolean; n, prev, i: integer; a: Annot.Annotation;
    s: array Scan.MaxLexeme of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  assert((first = Ast.NoNode) or Ast.IsNode(t, first), 22);
  assert((kind >= 1) & (kind <= Annot.MaxKind), 23);
  result := false; text[0] := 0X; prev := Ast.NoNode; n := first;
  (*@ invariant -: prev -- описание перед n
      variant: Ast.Count(t) - n
  *)
  while (n # Ast.NoNode) & (n # proc) do prev := n; n := Ast.Next(t, n) end;
  if (n = proc) & (prev # Ast.NoNode) & (Ast.Kind(t, prev) = Ast.NAnnot)
      & (Ast.StringLength(t, Ast.Str(t, prev)) < len(s)) then
    Ast.GetString(t, Ast.Str(t, prev), s);
    a := Annot.Parse(s, Ast.Line(t, prev), Ast.Col(t, prev) + 3, Diag.New());
    i := Annot.Find(a, kind, 0);
    if i >= 0 then
      result := true;
      if Annot.TextLength(a, i) < len(text) then Annot.GetText(a, i, text) end
    end
  end;
  return result
end Clause;

(*@ purpose: Имя из клаузы symbol аннотации процедуры proc (Y-2): аннотация -- описание
      списка first прямо перед proc. Ложь, если клаузы нет.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    pre 22: (first = Ast.NoNode) or Ast.IsNode(t, first)
    modifies: name
    example: перед procedure Trap аннотация с symbol: okc_trap -- истина, name = "okc_trap"
*)
procedure Symbol*(t: Ast.Tree; first, proc: integer; var name: array of char): boolean;
  var result: boolean;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  assert((first = Ast.NoNode) or Ast.IsNode(t, first), 22);
  result := Clause(t, first, proc, Annot.KSymbol, name);
  return result
end Symbol;

(*@ purpose: У процедуры proc списка описаний first есть клауза interrupt (Y-4,
      docs/KERNEL.md): процедура -- обработчик прерывания.
    pre 20: t # nil
    pre 21: Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl)
    pre 22: (first = Ast.NoNode) or Ast.IsNode(t, first)
    modifies: -
    example: перед procedure Tick аннотация с interrupt: IRQ 0 -- истина
*)
procedure Interrupt*(t: Ast.Tree; first, proc: integer): boolean;
  var result: boolean; text: array Scan.MaxLexeme of char;
begin
  assert(t # nil, 20);
  assert(Ast.IsNode(t, proc) & (Ast.Kind(t, proc) = Ast.NProcDecl), 21);
  assert((first = Ast.NoNode) or Ast.IsNode(t, first), 22);
  result := Clause(t, first, proc, Annot.KInterrupt, text);
  return result
end Interrupt;

end ModKind.
