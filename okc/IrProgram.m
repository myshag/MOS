(*@ module: IrProgram
    kind: lib
    purpose: Текст IR всей проверенной программы: начало файла, записи, модули по порядку
      проверки, функции освобождения линейных указателей и функция @okc_main.
    note: Вызывается только для программы без ошибок. Модули выводятся в порядке проверки
      Sema (импортируемые раньше), @okc_main вызывает их тела в том же порядке.
*)
module IrProgram;

import IrBuf, IrCtx, IrLinear, IrModule, IrPrelude, Sema, Unit;

(*@ purpose: Записать в g таблицу модулей программы (области и имена) из s.
    pre 20: (g # nil) & (s # nil)
    pre 21: (Sema.OrderCount(s) >= 1) & (Sema.OrderCount(s) <= IrCtx.MaxMods)
    post 60: g.nmods = Sema.OrderCount(s)
    modifies: g^
    example: для программы M с импортом Out -- два модуля
*)
procedure Modules(g: IrCtx.Gen; s: Sema.Sema);
  var k: integer;
begin
  assert((g # nil) & (s # nil), 20);
  assert((Sema.OrderCount(s) >= 1) & (Sema.OrderCount(s) <= IrCtx.MaxMods), 21);
  g.nmods := Sema.OrderCount(s);
  for k := 0 to g.nmods - 1 do
    g.c := Unit.Ctx(Sema.Ordered(s, k)); g.modScopes[k] := g.c.modScope;
    Unit.GetName(Sema.Ordered(s, k), g.modNames[k])
  end;
  assert(g.nmods = Sema.OrderCount(s), 60)
end Modules;

(*@ purpose: Дописать в prog текст IR программы, проверенной в s.
    pre 20: (s # nil) & (prog # nil)
    pre 21: (Sema.OrderCount(s) >= 1) & (Sema.OrderCount(s) <= IrCtx.MaxMods)
    modifies: prog^, s^
    example: Generate(s, prog) для программы из одного модуля
*)
procedure Generate*(s: Sema.Sema; prog: IrBuf.Buf);
  var g: IrCtx.Gen; k: integer; u: Unit.Unit;
begin
  assert((s # nil) & (prog # nil), 20);
  assert((Sema.OrderCount(s) >= 1) & (Sema.OrderCount(s) <= IrCtx.MaxMods), 21);
  g := IrCtx.New();
  Modules(g, s);
  IrPrelude.Write(prog, g.c.types);
  for k := 0 to g.nmods - 1 do
    u := Sema.Ordered(s, k);
    g.c := Unit.Ctx(u); copy(g.modNames[k], g.modName);
    IrModule.Module(g, Unit.Root(u), Sema.IsStd(s, k), prog)
  end;
  IrLinear.Pending(g, prog);
  IrBuf.Str(prog, "define void @okc_main() {"); IrBuf.Ln(prog);
  for k := 0 to g.nmods - 1 do
    IrBuf.Str(prog, "  call void @"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, g.modNames[k]);
    IrBuf.Str(prog, ".%init"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, "()"); IrBuf.Ln(prog)
  end;
  IrBuf.Str(prog, "  ret void"); IrBuf.Ln(prog); IrBuf.Str(prog, "}"); IrBuf.Ln(prog)
end Generate;

end IrProgram.
