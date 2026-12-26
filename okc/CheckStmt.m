(*@ module: CheckStmt
    kind: lib
    purpose: Проверка последовательностей операторов: обход вложенных операторов и вызов
      проверок простых операторов и заголовков.
    note: Обход спускается только в узлы с номером меньше узла-владельца списка (дерево
      парсера строится снизу вверх), поэтому номер владельца -- вариант рекурсии. Аннотации
      в списках пропускаются. Ошибки сообщаются в c.diag.
*)
module CheckStmt;

import Ast, CheckCase, CheckCtx, CheckFor, CheckSimple, CheckTask;

(*@ purpose: Проверить список операторов first, принадлежащий узлу owner (процедуре, модулю
      или составному оператору); узлы с номером не меньше owner пропускаются.
    pre 20: c # nil
    pre 21: (owner >= 1) & (owner <= Ast.Count(c.tree))
    pre 22: (first = Ast.NoNode) or Ast.IsNode(c.tree, first)
    variant: owner
    modifies: c.diag^, c.names^, c.types^, c.sem^
    example: Seq(c, proc, Ast.Child(c.tree, proc, 3)) проверяет тело процедуры proc
*)
procedure Seq*(c: CheckCtx.Ctx; owner, first: integer);
  var s, k, arm: integer;
begin
  assert(c # nil, 20);
  assert((owner >= 1) & (owner <= Ast.Count(c.tree)), 21);
  assert((first = Ast.NoNode) or Ast.IsNode(c.tree, first), 22);
  s := first;
  (*@ invariant -: операторы списка до s проверены
      variant: owner - s
  *)
  while (s # Ast.NoNode) & (s < owner) do
    k := Ast.Kind(c.tree, s);
    if k = Ast.NAssign then CheckSimple.Assign(c, s)
    elsif k = Ast.NCallStmt then CheckSimple.CallStmt(c, s)
    elsif k = Ast.NReturn then CheckSimple.Return(c, s)
    elsif k = Ast.NSpawn then CheckTask.Spawn(c, s)
    elsif k = Ast.NSelectStmt then
      arm := Ast.Child(c.tree, s, 0);
      (*@ invariant -: альтернативы до arm проверены
          variant: s - arm
      *)
      while (arm # Ast.NoNode) & (arm < s) do
        CheckTask.Alt(c, arm); Seq(c, s, Ast.Child(c.tree, arm, 2)); arm := Ast.Next(c.tree, arm)
      end;
      Seq(c, s, Ast.Child(c.tree, s, 1))
    elsif k = Ast.NIf then
      CheckSimple.Cond(c, Ast.Child(c.tree, s, 0));
      Seq(c, s, Ast.Child(c.tree, s, 1)); Seq(c, s, Ast.Child(c.tree, s, 2))
    elsif k = Ast.NWhile then
      CheckSimple.Cond(c, Ast.Child(c.tree, s, 0)); Seq(c, s, Ast.Child(c.tree, s, 1))
    elsif k = Ast.NRepeat then
      Seq(c, s, Ast.Child(c.tree, s, 0)); CheckSimple.Cond(c, Ast.Child(c.tree, s, 1))
    elsif k = Ast.NFor then CheckFor.Head(c, s); Seq(c, s, Ast.Child(c.tree, s, 3))
    elsif k = Ast.NCase then
      CheckCase.Head(c, s); arm := Ast.Child(c.tree, s, 1);
      (*@ invariant -: операторы вариантов до arm проверены
          variant: s - arm
      *)
      while (arm # Ast.NoNode) & (arm < s) do
        Seq(c, s, Ast.Child(c.tree, arm, 1)); arm := Ast.Next(c.tree, arm)
      end;
      Seq(c, s, Ast.Child(c.tree, s, 2))
    end;
    s := Ast.Next(c.tree, s)
  end
end Seq;

end CheckStmt.
