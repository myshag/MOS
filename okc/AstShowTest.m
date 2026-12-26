(*@ module: AstShowTest
    kind: test
    purpose: Тесты контракта AstShow.
*)
module AstShowTest;

import Ast, AstShow, Out, Scan, Strings;

var
  t: Ast.Tree;
  s: array 256 of char;
  small: array 4 of char;
  ex: array 256 of char;
  a, b, c, n, m: integer;

(*@ purpose: Создать узел вида kind со строкой str.
    modifies: state
*)
procedure Mk(kind: integer; str: array of char): integer;
  var node: integer;
begin
  node := Ast.Add(t, kind, 1, 1);
  if str # "" then Ast.SetStr(t, node, Ast.AddString(t, str)) end;
  return node
end Mk;

(*@ purpose: Проверить представление узла node.
    modifies: state
*)
procedure Check(node: integer; expected: array of char);
begin
  AstShow.Render(t, node, s);
  assert(s = expected)
end Check;

begin
  t := Ast.New();

  (* листья *)
  Check(Mk(Ast.NIdent, "abc"), "abc");
  n := Mk(Ast.NIntLit, ""); Ast.SetVal(t, n, 0); Check(n, "0");
  n := Mk(Ast.NIntLit, ""); Ast.SetVal(t, n, 2147483648); Check(n, "2147483648");
  n := Mk(Ast.NIntLit, ""); Ast.SetVal(t, n, max(longint)); Check(n, "9223372036854775807");
  n := Mk(Ast.NIntLit, ""); Ast.SetVal(t, n, -5); Check(n, "-5");
  Check(Mk(Ast.NRealLit, "1.5E3"), "1.5E3");
  n := Mk(Ast.NCharLit, ""); Ast.SetVal(t, n, 65); Check(n, "#65");
  Check(Mk(Ast.NStringLit, "hi there"), '"hi there"');
  Check(Mk(Ast.NNil, ""), "nil");

  (* квалифицированное имя *)
  a := Mk(Ast.NIdent, "M");
  b := Mk(Ast.NIdent, "T");
  Ast.SetChild(t, b, 0, a);
  Check(b, "M.T");

  (* операции: вложенность *)
  a := Mk(Ast.NIdent, "a");
  b := Mk(Ast.NIdent, "b");
  c := Mk(Ast.NIdent, "c");
  m := Mk(Ast.NBinary, "");
  Ast.SetVal(t, m, Scan.Times); Ast.SetChild(t, m, 0, b); Ast.SetChild(t, m, 1, c);
  n := Mk(Ast.NBinary, "");
  Ast.SetVal(t, n, Scan.Plus); Ast.SetChild(t, n, 0, a); Ast.SetChild(t, n, 1, m);
  Check(n, "(+ a (* b c))");
  n := Mk(Ast.NUnary, ""); Ast.SetVal(t, n, Scan.Minus); Ast.SetChild(t, n, 0, a);
  Check(n, "(- a)");
  n := Mk(Ast.NUnary, ""); Ast.SetVal(t, n, Scan.Tilde); Ast.SetChild(t, n, 0, a);
  Check(n, "(~ a)");
  n := Mk(Ast.NBinary, ""); Ast.SetVal(t, n, Scan.KwDiv); Ast.SetChild(t, n, 0, a);
  Ast.SetChild(t, n, 1, b);
  Check(n, "(div a b)");
  n := Mk(Ast.NBinary, ""); Ast.SetVal(t, n, Scan.Leq); Ast.SetChild(t, n, 0, a);
  Ast.SetChild(t, n, 1, b);
  Check(n, "(<= a b)");

  (* список аргументов, выбор, индекс, разыменование, множество *)
  a := Mk(Ast.NIdent, "f");
  b := Mk(Ast.NIdent, "x");
  c := Mk(Ast.NIdent, "y");
  Ast.SetNext(t, b, c);
  n := Mk(Ast.NCall, ""); Ast.SetChild(t, n, 0, a); Ast.SetChild(t, n, 1, b);
  Check(n, "(call f x y)");
  n := Mk(Ast.NCall, ""); Ast.SetChild(t, n, 0, a);
  Check(n, "(call f)");
  m := Mk(Ast.NSelect, "fld"); Ast.SetChild(t, m, 0, a);
  Check(m, "(. f fld)");
  n := Mk(Ast.NIndex, ""); Ast.SetChild(t, n, 0, m); Ast.SetChild(t, n, 1, b);
  Check(n, "([] (. f fld) x y)");
  n := Mk(Ast.NDeref, ""); Ast.SetChild(t, n, 0, a);
  Check(n, "(^ f)");
  b := Mk(Ast.NElement, ""); Ast.SetChild(t, b, 0, a);
  c := Mk(Ast.NElement, ""); Ast.SetChild(t, c, 0, a); Ast.SetChild(t, c, 1, a);
  Ast.SetNext(t, b, c);
  n := Mk(Ast.NSet, ""); Ast.SetChild(t, n, 0, b);
  Check(n, "(set (.. f) (.. f f))");
  n := Mk(Ast.NSet, "");
  Check(n, "(set)");


  (* защита: элемент списка с номером не меньше родителя *)
  a := Mk(Ast.NIdent, "p");
  b := Mk(Ast.NIdent, "q");
  n := Mk(Ast.NIndex, ""); Ast.SetChild(t, n, 0, a); Ast.SetChild(t, n, 1, b);
  m := Mk(Ast.NIdent, "late");
  Ast.SetNext(t, b, m);
  Check(n, "([] p q ?)");

  (* типы, поля, параметры *)
  a := Mk(Ast.NIdent, "integer");
  b := Mk(Ast.NIntLit, ""); Ast.SetVal(t, b, 10);
  n := Mk(Ast.NArrayType, ""); Ast.SetChild(t, n, 0, b); Ast.SetChild(t, n, 1, a);
  Check(n, "(array 10 integer)");
  n := Mk(Ast.NArrayType, ""); Ast.SetChild(t, n, 1, a);
  Check(n, "(array integer)");
  m := Mk(Ast.NPointerType, ""); Ast.SetChild(t, m, 0, a);
  Check(m, "(pointer integer)");
  c := Mk(Ast.NField, "x"); Ast.SetChild(t, c, 0, a); Ast.SetVal(t, c, 1);
  Check(c, "(field x* integer)");
  b := Mk(Ast.NField, "y"); Ast.SetChild(t, b, 0, a);
  Ast.SetNext(t, c, b);
  n := Mk(Ast.NRecordType, ""); Ast.SetChild(t, n, 0, c);
  Check(n, "(record (field x* integer) (field y integer))");
  n := Mk(Ast.NRecordType, "");
  Check(n, "(record)");
  b := Mk(Ast.NParam, "v"); Ast.SetChild(t, b, 0, a);
  c := Mk(Ast.NParam, "w"); Ast.SetChild(t, c, 0, a); Ast.SetVal(t, c, 1);
  Ast.SetNext(t, b, c);
  n := Mk(Ast.NProcType, ""); Ast.SetChild(t, n, 0, b); Ast.SetChild(t, n, 1, a);
  Check(n, "(proc (param v integer) (var w integer) integer)");
  n := Mk(Ast.NProcType, "");
  Check(n, "(proc)");

  (* операторы *)
  a := Mk(Ast.NIdent, "x");
  b := Mk(Ast.NIdent, "y");
  c := Mk(Ast.NAssign, ""); Ast.SetChild(t, c, 0, a); Ast.SetChild(t, c, 1, b);
  Check(c, "(:= x y)");
  n := Mk(Ast.NCallStmt, ""); Ast.SetChild(t, n, 0, a);
  Check(n, "(do x)");
  Ast.SetVal(t, n, 1);
  Check(n, "(do() x)");
  m := Mk(Ast.NIf, ""); Ast.SetChild(t, m, 0, a); Ast.SetChild(t, m, 1, c);
  Check(m, "(if x (seq (:= x y)))");
  n := Mk(Ast.NIf, ""); Ast.SetChild(t, n, 0, a); Ast.SetChild(t, n, 1, c);
  Ast.SetChild(t, n, 2, m);
  Check(n, "(if x (seq (:= x y)) (seq (if x (seq (:= x y)))))");
  n := Mk(Ast.NWhile, ""); Ast.SetChild(t, n, 0, a);
  Check(n, "(while x (seq))");
  n := Mk(Ast.NRepeat, ""); Ast.SetChild(t, n, 1, a); Ast.SetChild(t, n, 0, c);
  Check(n, "(repeat (seq (:= x y)) x)");
  n := Mk(Ast.NFor, "i"); Ast.SetChild(t, n, 0, a); Ast.SetChild(t, n, 1, b);
  Check(n, "(for i x y (seq))");
  n := Mk(Ast.NReturn, "");
  Check(n, "(return)");
  Ast.SetChild(t, n, 0, a);
  Check(n, "(return x)");
  n := Mk(Ast.NRange, ""); Ast.SetChild(t, n, 0, a);
  m := Mk(Ast.NArm, ""); Ast.SetChild(t, m, 0, n); Ast.SetChild(t, m, 1, c);
  Check(m, "(arm (.. x) (seq (:= x y)))");
  n := Mk(Ast.NCase, ""); Ast.SetChild(t, n, 0, a); Ast.SetChild(t, n, 1, m);
  Check(n, "(case x (arm (.. x) (seq (:= x y))) (else))");
  Ast.SetChild(t, n, 2, c);
  Check(n, "(case x (arm (.. x) (seq (:= x y))) (else (:= x y)))");
  n := Mk(Ast.NAnnot, " pre 1: a ");
  Check(n, '(@ " pre 1: a ")');

  (* описания, процедуры, модуль *)
  a := Mk(Ast.NIdent, "integer");
  b := Mk(Ast.NIntLit, ""); Ast.SetVal(t, b, 10);
  c := Mk(Ast.NConstDecl, "N"); Ast.SetChild(t, c, 0, b); Ast.SetVal(t, c, 1);
  Check(c, "(const N* 10)");
  n := Mk(Ast.NTypeDecl, "T"); Ast.SetChild(t, n, 0, a);
  Check(n, "(type T integer)");
  Ast.SetNext(t, c, n);
  m := Mk(Ast.NVarDecl, "x"); Ast.SetChild(t, m, 0, a);
  Check(m, "(vdecl x integer)");
  Ast.SetNext(t, n, m);
  b := Mk(Ast.NParam, "p"); Ast.SetChild(t, b, 0, a);
  n := Mk(Ast.NProcDecl, "P"); Ast.SetChild(t, n, 0, b); Ast.SetChild(t, n, 1, a);
  Check(n, "(procdecl P (param p integer) integer)");
  Ast.SetChild(t, n, 2, m);
  Ast.SetVal(t, n, 1);
  Check(n, "(procdecl P* (param p integer) integer (locals (vdecl x integer)))");
  Ast.SetNext(t, m, n);
  Ast.SetChild(t, n, 2, Ast.NoNode);
  Ast.SetChild(t, n, 3, a);
  Check(n, "(procdecl P* (param p integer) integer (body integer))");
  m := Mk(Ast.NForward, "Q"); Ast.SetChild(t, m, 0, b);
  Check(m, "(forward Q (param p integer))");
  b := Mk(Ast.NImport, "Out");
  Check(b, "(import Out)");
  m := Mk(Ast.NModule, "M"); Ast.SetChild(t, m, 0, b); Ast.SetChild(t, m, 1, c);
  ex := "(module M (imports (import Out)) (decls (const N* 10) (type T integer) ";
  Strings.Append("(vdecl x integer) (procdecl P* (param p integer) integer ", ex);
  Strings.Append("(body integer))))", ex);
  Check(m, ex);
  n := Mk(Ast.NAnnot, " a: b ");
  m := Mk(Ast.NModule, "N"); Ast.SetChild(t, m, 3, n);
  Check(m, '(module N (header (@ " a: b ")))');

  (* несуществующий узел и усечение до размера буфера *)
  Check(Ast.NoNode, "?");
  Check(Ast.Count(t) + 5, "?");
  n := Mk(Ast.NIdent, "abcdefghij");
  AstShow.Render(t, n, small);
  assert(small = "abc");

  Out.String("AstShowTest: OK"); Out.Ln
end AstShowTest.
