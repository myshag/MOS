(*@ module: IrProgram
    kind: lib
    purpose: Текст IR всей проверенной программы: начало файла, записи, модули по порядку
      проверки, функции освобождения линейных указателей и функция @okc_main.
    note: Вызывается только для программы без ошибок. Модули выводятся в порядке проверки
      Sema (импортируемые раньше), @okc_main вызывает их тела в том же порядке. Корень --
      последний модуль. Сервис, который не корень, -- заглушка (IrService.Client); корень-сервис
      -- сервер: после тел модулей @okc_main вызывает okc_svc_serve (PROCESSES.md, раздел 6.2),
      а @okc_state сохраняет и восстанавливает переменные всех модулей, кроме модулей вида
      system -- рантайма процесса: задачи, кучи, каналы (V-11). Функции встроенного модуля
      Machine, внешние функции клауз symbol и входы обработчиков прерываний выводит IrSystem.
      Корни сборщика (docs/IR.md, раздел 3): @okc.gc = [вершина теневого стека, таблица
      глобальных переменных с указателями @okc.gc.globals].
*)
module IrProgram;

import IrBuf, IrCtx, IrModule, IrService, IrSystem, Sema, Unit;

const
  Prime = 2147483647;   (* модуль свёртки отпечатков состояния модулей *)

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

(*@ purpose: Функции рантайма, которые определяют модули system программы s (Y-2).
    pre 20: (g # nil) & (s # nil) & (g.nmods = Sema.OrderCount(s))
    modifies: g^
    example: для программы без модулей system -- {}
*)
procedure Defined(g: IrCtx.Gen; s: Sema.Sema): set;
  var result: set; k: integer; u: Unit.Unit;
begin
  assert((g # nil) & (s # nil) & (g.nmods = Sema.OrderCount(s)), 20);
  result := {};
  for k := 0 to g.nmods - 1 do
    u := Sema.Ordered(s, k);
    if ~Sema.IsStd(s, k) then
      g.c := Unit.Ctx(u); result := result + IrSystem.Defined(g, Unit.Root(u))
    end
  end;
  return result
end Defined;

(*@ purpose: Вывести модули программы s в prog; у программы-сервера (svc: корень -- сервис) --
      и функции состояния модулей, кроме модулей вида system (stated[k] -- у модуля k она
      есть): их переменные -- состояние рантайма процесса, не программы. Результат -- отпечаток
      состояния программы (V-11): 0, если сохранить его копией нельзя.
    pre 20: (g # nil) & (s # nil) & (prog # nil) & (g.nmods = Sema.OrderCount(s))
    post 60: result >= 0
    modifies: g^, prog^, s^, stated
    example: для программы без сервиса -- 1 (функций состояния нет)
*)
procedure Bodies(g: IrCtx.Gen; s: Sema.Sema; svc: boolean; defs: set; prog: IrBuf.Buf;
    var stated: array of boolean): longint;
  var result, f: longint; k: integer; u: Unit.Unit;
begin
  assert((g # nil) & (s # nil) & (prog # nil) & (g.nmods = Sema.OrderCount(s)), 20);
  result := 1;
  for k := 0 to g.nmods - 1 do
    u := Sema.Ordered(s, k); stated[k] := false;
    g.c := Unit.Ctx(u); copy(g.modNames[k], g.modName);
    if Sema.IsStd(s, k) & (g.modName = "Machine") then
      IrModule.Module(g, Unit.Root(u), IrModule.Builtin, prog); IrSystem.Machine(prog, defs)
    elsif Sema.IsStd(s, k) then IrModule.Module(g, Unit.Root(u), IrModule.Std, prog)
    elsif Sema.IsService(s, k) & (k < g.nmods - 1) then
      IrModule.Module(g, Unit.Root(u), IrModule.Stub, prog); IrService.Client(g, Unit.Root(u), prog)
    else
      g.serving := Sema.IsService(s, k); IrSystem.Mark(g, Unit.Root(u));
      IrModule.Module(g, Unit.Root(u), IrModule.Plain, prog);
      if g.serving then IrService.Server(g, Unit.Root(u), prog) end;
      IrSystem.Symbols(g, Unit.Root(u), prog); IrSystem.Interrupts(g, Unit.Root(u), prog);
      stated[k] := svc & ~g.system; g.serving := false; g.system := false
    end;
    if stated[k] then
      f := IrService.State(g, Unit.Root(u), prog);
      if (f < 0) or (result = 0) then result := 0 else result := (result * 1000003 + f) mod Prime
      end
    end
  end;
  assert(result >= 0, 60);
  return result
end Bodies;

(*@ purpose: Дописать в prog имя служебной функции модуля k: @"M.%suffix".
    pre 20: (g # nil) & (prog # nil) & (k >= 0) & (k < g.nmods)
    modifies: prog^
    example: @"Store.%state"
*)
procedure Sym(g: IrCtx.Gen; k: integer; suffix: array of char; prog: IrBuf.Buf);
begin
  assert((g # nil) & (prog # nil) & (k >= 0) & (k < g.nmods), 20);
  IrBuf.Str(prog, "@"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, g.modNames[k]);
  IrBuf.Str(prog, ".%"); IrBuf.Str(prog, suffix); IrBuf.Char(prog, 22X)
end Sym;

(*@ purpose: Дописать в prog состояние программы-сервера (V-11): @okc_state(буфер, op) --
      функции состояния модулей stated по порядку, @okc_state_fp -- отпечаток fp.
    pre 20: (g # nil) & (prog # nil) & (fp >= 0)
    modifies: prog^
    example: define internal ptr @okc_state(ptr %s.0, i32 %op) { ... }
*)
procedure State(g: IrCtx.Gen; fp: longint; var stated: array of boolean; prog: IrBuf.Buf);
  var k, n: integer;
begin
  assert((g # nil) & (prog # nil) & (fp >= 0), 20);
  IrBuf.Str(prog, "@okc_state_fp = internal constant i64 "); IrBuf.Int(prog, fp); IrBuf.Ln(prog);
  IrBuf.Str(prog, "define internal ptr @okc_state(ptr %s.0, i32 %op) noredzone {"); IrBuf.Ln(prog);
  n := 0;
  for k := 0 to g.nmods - 1 do
    if stated[k] then
      IrBuf.Str(prog, "  %s."); IrBuf.Int(prog, n + 1); IrBuf.Str(prog, " = call ptr ");
      Sym(g, k, "state", prog); IrBuf.Str(prog, "(ptr %s."); IrBuf.Int(prog, n);
      IrBuf.Str(prog, ", i32 %op)"); IrBuf.Ln(prog); inc(n)
    end
  end;
  IrBuf.Str(prog, "  ret ptr %s."); IrBuf.Int(prog, n); IrBuf.Ln(prog);
  IrBuf.Str(prog, "}"); IrBuf.Ln(prog)
end State;

(*@ purpose: Дописать в prog вызовы манифеста-корня (раздел 8.1): план строит Build, а
      Deploy.Print печатает его для пускача.
    pre 20: (g # nil) & (prog # nil) & (g.nmods >= 1)
    modifies: prog^
    example: %plan = call ptr @"Deploy.New"() ...
*)
procedure Plan(g: IrCtx.Gen; prog: IrBuf.Buf);
begin
  assert((g # nil) & (prog # nil) & (g.nmods >= 1), 20);
  IrBuf.Str(prog, "  %plan = call ptr @"); IrBuf.Char(prog, 22X);
  IrBuf.Str(prog, "Deploy.New"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, "()"); IrBuf.Ln(prog);
  IrBuf.Str(prog, "  call void @"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, g.modNames[g.nmods - 1]);
  IrBuf.Str(prog, ".Build"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, "(ptr %plan)"); IrBuf.Ln(prog);
  IrBuf.Str(prog, "  call void @"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, "Deploy.Print");
  IrBuf.Char(prog, 22X); IrBuf.Str(prog, "(ptr %plan)"); IrBuf.Ln(prog)
end Plan;

(*@ purpose: Дописать в prog корни сборщика: @okc.gc и таблицу глобальных @okc.gc.globals
      из g.roots.
    pre 20: (g # nil) & (prog # nil) & (g.nroots >= 0)
    post 60: IrBuf.Length(g.roots) = 0
    modifies: g.roots^, prog^
    example: @okc.gc = internal global [2 x ptr] [ptr null, ptr @okc.gc.globals]
*)
procedure Roots(g: IrCtx.Gen; prog: IrBuf.Buf);
begin
  assert((g # nil) & (prog # nil) & (g.nroots >= 0), 20);
  IrBuf.Str(prog, "@okc.gc.globals = internal global { i64, ["); IrBuf.Int(prog, g.nroots);
  IrBuf.Str(prog, " x { ptr, ptr, i64 }] } { i64 "); IrBuf.Int(prog, g.nroots);
  IrBuf.Str(prog, ", ["); IrBuf.Int(prog, g.nroots); IrBuf.Str(prog, " x { ptr, ptr, i64 }] ");
  if g.nroots = 0 then IrBuf.Str(prog, "zeroinitializer")
  else IrBuf.Char(prog, "["); IrBuf.Move(prog, g.roots); IrBuf.Char(prog, "]")
  end;
  IrBuf.Str(prog, " }"); IrBuf.Ln(prog);
  IrBuf.Str(prog, "@okc.gc = internal global [2 x ptr] [ptr null, ptr @okc.gc.globals]");
  IrBuf.Ln(prog);
  IrBuf.Clear(g.roots);
  assert(IrBuf.Length(g.roots) = 0, 60)
end Roots;

(*@ purpose: Дописать в prog текст IR программы, проверенной в s.
    pre 20: (s # nil) & (prog # nil)
    pre 21: (Sema.OrderCount(s) >= 1) & (Sema.OrderCount(s) <= IrCtx.MaxMods)
    modifies: prog^, s^
    example: Generate(s, prog) для программы из одного модуля
*)
procedure Generate*(s: Sema.Sema; prog: IrBuf.Buf);
  var g: IrCtx.Gen; k: integer; svc: boolean; fp: longint; defs: set;
    stated: array IrCtx.MaxMods of boolean;
begin
  assert((s # nil) & (prog # nil), 20);
  assert((Sema.OrderCount(s) >= 1) & (Sema.OrderCount(s) <= IrCtx.MaxMods), 21);
  g := IrCtx.New();
  Modules(g, s);
  defs := Defined(g, s); IrSystem.Prelude(g, defs, prog);
  svc := Sema.IsService(s, g.nmods - 1);
  fp := Bodies(g, s, svc, defs, prog, stated);
  if svc then State(g, fp, stated, prog) end;
  Roots(g, prog);
  IrBuf.Str(prog, "define void @okc_main() noredzone {"); IrBuf.Ln(prog);
  for k := 0 to g.nmods - 1 do
    IrBuf.Str(prog, "  call void "); Sym(g, k, "init", prog); IrBuf.Str(prog, "()"); IrBuf.Ln(prog)
  end;
  if svc then
    IrBuf.Str(prog, "  call void @okc_svc_serve(ptr "); Sym(g, g.nmods - 1, "svc", prog);
    IrBuf.Str(prog, ")"); IrBuf.Ln(prog)
  end;
  if Sema.IsDeploy(s, g.nmods - 1) then Plan(g, prog) end;
  IrBuf.Str(prog, "  ret void"); IrBuf.Ln(prog); IrBuf.Str(prog, "}"); IrBuf.Ln(prog)
end Generate;

end IrProgram.
