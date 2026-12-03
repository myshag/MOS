(*@ module: IrProgram
    kind: lib
    purpose: Текст IR всей проверенной программы: начало файла, записи, модули по порядку
      проверки, функции освобождения линейных указателей и функция @okc_main.
    note: Вызывается только для программы без ошибок. Модули выводятся в порядке проверки
      Sema (импортируемые раньше), @okc_main вызывает их тела в том же порядке. Корень --
      последний модуль. Сервис, который не корень, -- заглушка (IrService.Client); корень-сервис
      -- сервер: после тел модулей @okc_main вызывает okc_svc_serve (PROCESSES.md, раздел 6.2).
*)
module IrProgram;

import IrBuf, IrCtx, IrModule, IrPrelude, IrService, Sema, Unit;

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
    if Sema.IsStd(s, k) then IrModule.Module(g, Unit.Root(u), IrModule.Std, prog)
    elsif Sema.IsService(s, k) & (k < g.nmods - 1) then
      IrModule.Module(g, Unit.Root(u), IrModule.Stub, prog); IrService.Client(g, Unit.Root(u), prog)
    else
      g.serving := Sema.IsService(s, k);
      IrModule.Module(g, Unit.Root(u), IrModule.Plain, prog);
      if g.serving then IrService.Server(g, Unit.Root(u), prog) end;
      g.serving := false
    end
  end;
  IrBuf.Str(prog, "define void @okc_main() {"); IrBuf.Ln(prog);
  for k := 0 to g.nmods - 1 do
    IrBuf.Str(prog, "  call void @"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, g.modNames[k]);
    IrBuf.Str(prog, ".%init"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, "()"); IrBuf.Ln(prog)
  end;
  if Sema.IsService(s, g.nmods - 1) then
    IrBuf.Str(prog, "  call void @okc_svc_serve(ptr @"); IrBuf.Char(prog, 22X);
    IrBuf.Str(prog, g.modNames[g.nmods - 1]); IrBuf.Str(prog, ".%svc"); IrBuf.Char(prog, 22X);
    IrBuf.Str(prog, ")"); IrBuf.Ln(prog)
  end;
  IrBuf.Str(prog, "  ret void"); IrBuf.Ln(prog); IrBuf.Str(prog, "}"); IrBuf.Ln(prog)
end Generate;

end IrProgram.
