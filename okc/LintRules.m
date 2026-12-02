(*@ module: LintRules
    kind: lib
    purpose: Свести проверки линтера по дереву модуля в один вызов.
    note: Порядок: контракты и циклы, уровень модуля, имена и разделы, рамка и return, размер.
*)
module LintRules;

import Ast, Diag, LintContract, LintFrame, LintModule, LintNames, LintSize;

(*@ purpose: Выполнить все правила линтера для модуля с корнем root; ошибки дописываются в d.
    pre 20: (t # nil) & (d # nil)
    pre 21: Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule)
    modifies: d^
    example: модуль без заголовка даёт ошибку M-1
*)
procedure Check*(t: Ast.Tree; root: integer; d: Diag.List);
begin
  assert((t # nil) & (d # nil), 20);
  assert(Ast.IsNode(t, root) & (Ast.Kind(t, root) = Ast.NModule), 21);
  LintContract.Check(t, root, d);
  LintModule.Check(t, root, d);
  LintNames.Check(t, root, d);
  LintFrame.Check(t, root, d);
  LintSize.Check(t, root, d)
end Check;

end LintRules.
