(*@ module: Lint
    kind: lib
    purpose: Разобрать текст модуля и выполнить все проверки линтера, собрав диагностики.
    note: Если разбор остановлен ошибкой, правила не проверяются: дерево неполно.
*)
module Lint;

import Ast, Diag, LintContract, LintModule, LintNames, ParseDecl, PState;

(*@ purpose: Проверить модуль text: разбор и все правила линтера; диагностики дописываются в d.
    pre 20: d # nil
    modifies: d^
    note: text передаётся как var лишь чтобы не копировать большой текст на стек; не изменяется.
    example: текст с синтаксической ошибкой даёт одну диагностику, без ошибок разбора --
      диагностики правил
*)
procedure Source*(var text: array of char; d: Diag.List);
  var t: Ast.Tree; p: PState.Parser; root: integer;
begin
  assert(d # nil, 20);
  t := Ast.New();
  p := PState.New(text, t, d);
  root := ParseDecl.Module(p);
  if ~PState.Failed(p) then
    LintContract.Check(t, root, d);
    LintModule.Check(t, root, d);
    LintNames.Check(t, root, d)
  end
end Source;

end Lint.
