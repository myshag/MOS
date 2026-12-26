(*@ module: IrSystem
    kind: lib
    purpose: IR низкого уровня (docs/KERNEL.md): функции встроенного модуля Machine (адреса,
      память, порты, команды процессора, переключение задач -- встроенным ассемблером LLVM),
      внешние функции процедур с клаузой symbol (Y-2) и входы обработчиков прерываний
      (клауза interrupt, Y-4) модулей вида system; адрес входа (Machine.ProcAdr, Y-5) даёт
      IrLit.ProcAdr.
    note: Функции Machine -- internal alwaysinline, их параметры и результаты -- как у
      обычных процедур (integer -- i32, longint -- i64, var -- ptr). Внешняя функция symbol --
      обёртка: ptr в сигнатуре RtSym -- longint в процедуре (ptrtoint и inttoptr). Вход
      обработчика P -- функция @"M.P.%intr" с соглашением x86_intrcc (LLVM сохраняет регистры
      и выходит iretq): первый параметр -- кадр прерывания (byval), второй -- код ошибки; она
      вызывает обычную функцию процедуры P с адресом кадра и кодом, сколько их у P.
      Атрибут "stackrealign": LLVM 18 считает, что у прерывания с кодом ошибки стек на входе
      сдвинут так же, как без кода, и вызывает P с невыровненным стеком (SSE даёт #GP);
      выравнивание в начале входа от этого не зависит.
*)
module IrSystem;

import Ast, IrBuf, IrCtx, IrPrelude, ModKind, RtSym, Strings;

const
  NameLen = 64;     (* длина имени процедуры *)

(*@ purpose: Дописать строку text с переводом строки.
    pre 20: b # nil
    modifies: b^
*)
procedure L(b: IrBuf.Buf; text: array of char);
begin
  assert(b # nil, 20);
  IrBuf.Str(b, text); IrBuf.Ln(b)
end L;

(*@ purpose: Дописать заголовок функции @"Machine.name" с результатом ret и параметрами params.
    pre 20: b # nil
    modifies: b^
    example: define internal i64 @"Machine.Get8"(i64 %a) alwaysinline {
*)
procedure Head(b: IrBuf.Buf; ret, name, params: array of char);
begin
  assert(b # nil, 20);
  IrBuf.Str(b, "define internal "); IrBuf.Str(b, ret); IrBuf.Str(b, " @"); IrBuf.Char(b, 22X);
  IrBuf.Str(b, "Machine."); IrBuf.Str(b, name); IrBuf.Char(b, 22X); IrBuf.Char(b, "(");
  IrBuf.Str(b, params); IrBuf.Str(b, ") alwaysinline noredzone {"); IrBuf.Ln(b)
end Head;

(*@ purpose: Дописать вызов встроенного ассемблера: def (или "" -- без значения) = call ret
      asm sideeffect "text", "cons"(args).
    pre 20: b # nil
    modifies: b^
    example: %v = call i8 asm sideeffect "inb %dx, %al", "={al},{dx},~{memory}"(i16 %d)
*)
procedure Asm(b: IrBuf.Buf; def, ret, text, cons, args: array of char);
begin
  assert(b # nil, 20);
  IrBuf.Str(b, "  ");
  if def # "" then IrBuf.Str(b, def); IrBuf.Str(b, " = ") end;
  IrBuf.Str(b, "call "); IrBuf.Str(b, ret); IrBuf.Str(b, " asm sideeffect ");
  IrBuf.Char(b, 22X); IrBuf.Str(b, text); IrBuf.Char(b, 22X); IrBuf.Str(b, ", ");
  IrBuf.Char(b, 22X); IrBuf.Str(b, cons); IrBuf.Char(b, 22X);
  IrBuf.Char(b, "("); IrBuf.Str(b, args); IrBuf.Char(b, ")"); IrBuf.Ln(b)
end Asm;

(*@ purpose: Число битов целого типа IR ty (i8, i16, i32, i64).
    pre 20: (len(ty) >= 3) & (ty[0] = "i")
    post 60: (result = 8) or (result = 16) or (result = 32) or (result = 64)
    modifies: -
    example: Bits("i16") = 16
*)
procedure Bits(ty: array of char): integer;
  var result: integer;
begin
  assert((len(ty) >= 3) & (ty[0] = "i"), 20);
  if ty[1] = "8" then result := 8
  elsif ty[1] = "1" then result := 16
  elsif ty[1] = "3" then result := 32
  else result := 64
  end;
  assert((result = 8) or (result = 16) or (result = 32) or (result = 64), 60);
  return result
end Bits;

(*@ purpose: Дописать dst = значение src типа tf, приведённое к типу tt (trunc, zext или
      то же значение).
    pre 20: (b # nil) & (len(tf) >= 3) & (tf[0] = "i") & (len(tt) >= 3) & (tt[0] = "i")
    modifies: b^
    example: %r = zext i8 %v to i64
*)
procedure Fit(b: IrBuf.Buf; dst, src, tf, tt: array of char);
begin
  assert((b # nil) & (len(tf) >= 3) & (tf[0] = "i") & (len(tt) >= 3) & (tt[0] = "i"), 20);
  IrBuf.Str(b, "  "); IrBuf.Str(b, dst); IrBuf.Str(b, " = ");
  if Bits(tf) = Bits(tt) then
    IrBuf.Str(b, "or "); IrBuf.Str(b, tf); IrBuf.Char(b, " "); IrBuf.Str(b, src);
    IrBuf.Str(b, ", 0")
  else
    if Bits(tf) > Bits(tt) then IrBuf.Str(b, "trunc ") else IrBuf.Str(b, "zext ") end;
    IrBuf.Str(b, tf); IrBuf.Char(b, " "); IrBuf.Str(b, src); IrBuf.Str(b, " to ");
    IrBuf.Str(b, tt)
  end;
  IrBuf.Ln(b)
end Fit;

(*@ purpose: Функции Machine.GetN и Machine.PutN для типа ty: чтение и запись по адресу.
    pre 20: (b # nil) & (len(ty) >= 3) & (ty[0] = "i")
    modifies: b^
    example: Access(b, "Get8", "Put8", "i8")
*)
procedure Access(b: IrBuf.Buf; get, put, ty: array of char);
begin
  assert((b # nil) & (len(ty) >= 3) & (ty[0] = "i"), 20);
  Head(b, "i64", get, "i64 %a");
  L(b, "  %p = inttoptr i64 %a to ptr");
  IrBuf.Str(b, "  %v = load volatile "); IrBuf.Str(b, ty); IrBuf.Str(b, ", ptr %p"); IrBuf.Ln(b);
  Fit(b, "%r", "%v", ty, "i64");
  L(b, "  ret i64 %r"); L(b, "}");
  Head(b, "void", put, "i64 %a, i64 %v");
  L(b, "  %p = inttoptr i64 %a to ptr");
  Fit(b, "%w", "%v", "i64", ty);
  IrBuf.Str(b, "  store volatile "); IrBuf.Str(b, ty); IrBuf.Str(b, " %w, ptr %p"); IrBuf.Ln(b);
  L(b, "  ret void"); L(b, "}")
end Access;

(*@ purpose: Функции Machine.InN и Machine.OutN для типа ty и регистра reg (al, ax, eax).
    pre 20: (b # nil) & (len(ty) >= 3) & (ty[0] = "i")
    modifies: b^
    example: Port(b, "8", "i8", "b", "al")
*)
procedure Port(b: IrBuf.Buf; n, ty, suffix, reg: array of char);
  var name, text, cons, args: array NameLen of char;
begin
  assert((b # nil) & (len(ty) >= 3) & (ty[0] = "i"), 20);
  name := "In"; Strings.Append(n, name);
  Head(b, "i32", name, "i32 %port");
  L(b, "  %d = trunc i32 %port to i16");
  text := "in"; Strings.Append(suffix, text); Strings.Append(" %dx, %", text);
  Strings.Append(reg, text);
  cons := "={"; Strings.Append(reg, cons); Strings.Append("},{dx},~{memory}", cons);
  Asm(b, "%v", ty, text, cons, "i16 %d");
  Fit(b, "%r", "%v", ty, "i32");
  L(b, "  ret i32 %r"); L(b, "}");
  name := "Out"; Strings.Append(n, name);
  Head(b, "void", name, "i32 %port, i32 %v");
  L(b, "  %d = trunc i32 %port to i16");
  Fit(b, "%w", "%v", "i32", ty);
  text := "out"; Strings.Append(suffix, text); Strings.Append(" %", text);
  Strings.Append(reg, text);
  Strings.Append(", %dx", text);
  cons := "{"; Strings.Append(reg, cons); Strings.Append("},{dx},~{memory}", cons);
  args := ""; Strings.Append(ty, args); Strings.Append(" %w, i16 %d", args);
  Asm(b, "", "void", text, cons, args);
  L(b, "  ret void"); L(b, "}")
end Port;

(*@ purpose: Функция Machine.name без результата: одна команда text с операндами args.
    pre 20: b # nil
    modifies: b^
    example: Op(b, "Lgdt", "i64 %a", "lgdt ($0)", "r,~{memory}", "i64 %a")
*)
procedure Op(b: IrBuf.Buf; name, params, text, cons, args: array of char);
begin
  assert(b # nil, 20);
  Head(b, "void", name, params);
  Asm(b, "", "void", text, cons, args);
  L(b, "  ret void"); L(b, "}")
end Op;

(*@ purpose: Функции Machine.ReadCR и Machine.WriteCR: выбор регистра управления по номеру
      (0, 2, 3, 4, 8; другой номер -- CR0).
    pre 20: b # nil
    modifies: b^
    example: switch i32 %n, label %c0 [i32 2, label %c2 ...]
*)
procedure Control(b: IrBuf.Buf);
  var i, w: integer; regs, lab, def, ret, text: array NameLen of char;
begin
  assert(b # nil, 20);
  regs := "02348";
  for w := 0 to 1 do
    if w = 0 then Head(b, "i64", "ReadCR", "i32 %n")
    else Head(b, "void", "WriteCR", "i32 %n, i64 %v")
    end;
    L(b, "  switch i32 %n, label %c0 [i32 2, label %c2 i32 3, label %c3 i32 4, label %c4");
    L(b, "    i32 8, label %c8]");
    for i := 0 to 4 do
      lab := "c0:"; lab[1] := regs[i]; L(b, lab);
      def := "%v0"; def[2] := regs[i]; ret := "  ret i64 %v0"; ret[12] := regs[i];
      if w = 0 then
        text := "mov %cr0, $0"; text[7] := regs[i];
        Asm(b, def, "i64", text, "=r,~{memory}", ""); L(b, ret)
      else
        text := "mov $0, %cr0"; text[11] := regs[i];
        Asm(b, "", "void", text, "r,~{memory}", "i64 %v"); L(b, "  ret void")
      end
    end;
    L(b, "}")
  end
end Control;

(*@ purpose: Функции Machine.RdMsr, Machine.WrMsr и Machine.Rdtsc (пара eax, edx -- i64).
    pre 20: b # nil
    modifies: b^
    example: %v = call { i32, i32 } asm sideeffect "rdtsc", "={eax},={edx}"()
*)
procedure Msr(b: IrBuf.Buf);
  var i: integer;
begin
  assert(b # nil, 20);
  for i := 0 to 1 do
    if i = 0 then
      Head(b, "i64", "RdMsr", "i64 %m"); L(b, "  %n = trunc i64 %m to i32");
      Asm(b, "%v", "{ i32, i32 }", "rdmsr", "={eax},={edx},{ecx},~{memory}", "i32 %n")
    else
      Head(b, "i64", "Rdtsc", "");
      Asm(b, "%v", "{ i32, i32 }", "rdtsc", "={eax},={edx}", "")
    end;
    L(b, "  %lo = extractvalue { i32, i32 } %v, 0");
    L(b, "  %hi = extractvalue { i32, i32 } %v, 1");
    L(b, "  %l = zext i32 %lo to i64"); L(b, "  %h = zext i32 %hi to i64");
    L(b, "  %s = shl i64 %h, 32"); L(b, "  %r = or i64 %s, %l");
    L(b, "  ret i64 %r"); L(b, "}")
  end;
  Head(b, "void", "WrMsr", "i64 %m, i64 %v"); L(b, "  %n = trunc i64 %m to i32");
  L(b, "  %lo = trunc i64 %v to i32"); L(b, "  %s = lshr i64 %v, 32");
  L(b, "  %hi = trunc i64 %s to i32");
  Asm(b, "", "void", "wrmsr", "{ecx},{eax},{edx},~{memory}", "i32 %n, i32 %lo, i32 %hi");
  L(b, "  ret void"); L(b, "}")
end Msr;

(*@ purpose: Функции задач ядра (KTask): Machine.Switch -- обёртка функции @okc.switch
      (naked: кладёт на стек регистры, которые сохраняет вызываемая функция, MXCSR и слово
      управления x87, пишет rsp в from, переходит на стек to, снимает с него то же и выходит
      ret), Machine.Call -- вызов функции по адресу с одним указателем, Machine.CallIP и
      Machine.CallPI -- вызов функции void (i32, ptr) и ptr (ptr, i32) по адресу (сервисы
      KSvc: выполнить запрос, копия состояния), Machine.Roots -- адрес
      корней сборщика @okc.gc (вершина теневого стека задачи), Machine.Trap -- ловушка
      okc_trap (KTask, KChan: взаимная блокировка, нарушение контракта).
    pre 20: b # nil
    modifies: b^
    example: Machine.Switch(cur.sp, next.sp) -- call void @okc.switch(ptr %from, i64 %to)
*)
procedure Tasks(b: IrBuf.Buf);
  var text: array 512 of char;
begin
  assert(b # nil, 20);
  Head(b, "void", "Switch", "ptr %from, i64 %to");
  L(b, "  call void @okc.switch(ptr %from, i64 %to)"); L(b, "  ret void"); L(b, "}");
  L(b, "define internal void @okc.switch(ptr %from, i64 %to) naked noinline noredzone {");
  text := "pushq %rbp\0Apushq %rbx\0Apushq %r12\0Apushq %r13\0Apushq %r14\0Apushq %r15\0A";
  Strings.Append("subq $$8, %rsp\0Astmxcsr (%rsp)\0Afnstcw 4(%rsp)\0Amovq %rsp, (%rdi)\0A", text);
  Strings.Append("movq %rsi, %rsp\0Aldmxcsr (%rsp)\0Afldcw 4(%rsp)\0Aaddq $$8, %rsp\0A", text);
  Strings.Append("popq %r15\0Apopq %r14\0Apopq %r13\0Apopq %r12\0Apopq %rbx\0Apopq %rbp\0Aret",
    text);
  Asm(b, "", "void", text, "~{memory}", ""); L(b, "  unreachable"); L(b, "}");
  Head(b, "void", "Call", "i64 %fn, i64 %arg");
  L(b, "  %f = inttoptr i64 %fn to ptr"); L(b, "  %a = inttoptr i64 %arg to ptr");
  L(b, "  call void %f(ptr %a)"); L(b, "  ret void"); L(b, "}");
  Head(b, "void", "CallIP", "i64 %fn, i32 %i, i64 %p");
  L(b, "  %f = inttoptr i64 %fn to ptr"); L(b, "  %a = inttoptr i64 %p to ptr");
  L(b, "  call void %f(i32 %i, ptr %a)"); L(b, "  ret void"); L(b, "}");
  Head(b, "i64", "CallPI", "i64 %fn, i64 %p, i32 %i");
  L(b, "  %f = inttoptr i64 %fn to ptr"); L(b, "  %a = inttoptr i64 %p to ptr");
  L(b, "  %q = call ptr %f(ptr %a, i32 %i)"); L(b, "  %r = ptrtoint ptr %q to i64");
  L(b, "  ret i64 %r"); L(b, "}");
  Head(b, "i64", "Roots", "");
  L(b, "  %r = ptrtoint ptr @okc.gc to i64"); L(b, "  ret i64 %r"); L(b, "}");
  Head(b, "void", "Trap", "i32 %k, i32 %c, i64 %n, i32 %l");
  L(b, "  %p = inttoptr i64 %n to ptr");
  L(b, "  call void @okc_trap(i32 %k, i32 %c, ptr %p, i32 %l)"); L(b, "  unreachable"); L(b, "}")
end Tasks;

(*@ purpose: Функции процессов (docs/KERNEL.md, раздел 11): Machine.Syscall -- команда syscall
      (номер в rax, аргументы в rdi, rsi, rdx, r10; ядро MOS портит ещё rcx, r11, r8, r9 и
      xmm), Machine.User -- вход в кольцо 3 командой iretq, Machine.SysStack -- вершина стека
      ядра для syscall (@okc.ksp), Machine.SysEntry -- адрес входа syscall @okc.sysentry (0,
      если программа не даёт okc_syscall: entry ложно). Вход naked: rsp пользователя -- в
      @okc.usp, стек -- @okc.ksp, на нём rsp, rip (rcx) и rflags (r11) пользователя, вызов
      okc_syscall(rax, rdi, rsi, rdx, r10) с разрешёнными прерываниями, выход sysretq.
    pre 20: b # nil
    modifies: b^
    example: Machine.Syscall(39, 0, 0, 0, 0) -- getpid на Linux
*)
procedure Syscalls(b: IrBuf.Buf; entry: boolean);
  var text, cons: array 512 of char; i: integer; reg: array 16 of char;
begin
  assert(b # nil, 20);
  L(b, "@okc.ksp = internal global i64 0"); L(b, "@okc.usp = internal global i64 0");
  Head(b, "i64", "Syscall", "i64 %n, i64 %a, i64 %b, i64 %c, i64 %d");
  cons := "={rax},={rdi},={rsi},={rdx},={r10},0,1,2,3,4,~{rcx},~{r11},~{r8},~{r9}";
  for i := 0 to 15 do
    reg := ",~{xmm"; reg[6] := chr(ord("0") + i mod 10); reg[7] := "}"; reg[8] := 0X;
    if i >= 10 then reg[6] := "1"; reg[7] := chr(ord("0") + i mod 10); reg[8] := "}"; reg[9] := 0X
    end;
    Strings.Append(reg, cons)
  end;
  Strings.Append(",~{memory},~{dirflag},~{fpsr},~{flags}", cons);
  Asm(b, "%v", "{ i64, i64, i64, i64, i64 }", "syscall", cons,
    "i64 %n, i64 %a, i64 %b, i64 %c, i64 %d");
  L(b, "  %r = extractvalue { i64, i64, i64, i64, i64 } %v, 0"); L(b, "  ret i64 %r"); L(b, "}");
  Head(b, "void", "SysStack", "i64 %top");
  L(b, "  store volatile i64 %top, ptr @okc.ksp"); L(b, "  ret void"); L(b, "}");
  Head(b, "void", "User", "i64 %ip, i64 %sp, i64 %cs, i64 %ss");
  Asm(b, "", "void", "pushq $3\0Apushq $1\0Apushq $$0x202\0Apushq $2\0Apushq $0\0Airetq",
    "r,r,r,r,~{memory}", "i64 %ip, i64 %sp, i64 %cs, i64 %ss");
  L(b, "  unreachable"); L(b, "}");
  Head(b, "i64", "SysEntry", "");
  if entry then
    L(b, "  %r = ptrtoint ptr @okc.sysentry to i64"); L(b, "  ret i64 %r"); L(b, "}");
    L(b, "define internal void @okc.sysentry() naked noinline noredzone {");
    text := "movq %rsp, $0\0Amovq $1, %rsp\0Apushq $0\0Apushq %rcx\0Apushq %r11\0A";
    Strings.Append("subq $$8, %rsp\0Asti\0Amovq %r10, %r8\0Amovq %rdx, %rcx\0A", text);
    Strings.Append("movq %rsi, %rdx\0Amovq %rdi, %rsi\0Amovq %rax, %rdi\0Acall ${2:P}\0A", text);
    Strings.Append("cli\0Aaddq $$8, %rsp\0Apopq %r11\0Apopq %rcx\0Apopq %rsp\0Asysretq", text);
    Asm(b, "", "void", text, "*m,*m,s,~{memory}",
      "ptr elementtype(i64) @okc.usp, ptr elementtype(i64) @okc.ksp, ptr @okc_syscall");
    L(b, "  unreachable")
  else L(b, "  ret i64 0")
  end;
  L(b, "}")
end Syscalls;

(*@ purpose: Функции Machine.Adr, Machine.Copy и Machine.Fill.
    pre 20: b # nil
    modifies: b^
    example: %r = ptrtoint ptr %x to i64
*)
procedure Memory(b: IrBuf.Buf);
begin
  assert(b # nil, 20);
  Head(b, "i64", "Adr", "ptr %x");
  L(b, "  %r = ptrtoint ptr %x to i64"); L(b, "  ret i64 %r"); L(b, "}");
  Head(b, "void", "Copy", "i64 %src, i64 %dst, i64 %n");
  L(b, "  %s = inttoptr i64 %src to ptr"); L(b, "  %d = inttoptr i64 %dst to ptr");
  L(b, "  call void @llvm.memmove.p0.p0.i64(ptr %d, ptr %s, i64 %n, i1 false)");
  L(b, "  ret void"); L(b, "}");
  Head(b, "void", "Fill", "i64 %dst, i64 %n, i64 %v");
  L(b, "  %d = inttoptr i64 %dst to ptr"); L(b, "  %c = trunc i64 %v to i8");
  L(b, "  call void @llvm.memset.p0.i64(ptr %d, i8 %c, i64 %n, i1 false)");
  L(b, "  ret void"); L(b, "}")
end Memory;

(*@ purpose: Дописать в b все функции встроенного модуля Machine (docs/KERNEL.md, раздел 3);
      defs -- функции RtSym, которые даёт программа (okc_syscall -- нужен вход syscall).
    pre 20: b # nil
    post 60: IrBuf.Length(b) > oldLen
    old oldLen: IrBuf.Length(b)
    modifies: b^
    example: define internal i64 @"Machine.Adr"(ptr %x) alwaysinline { ... }
*)
procedure Machine*(b: IrBuf.Buf; defs: set);
  var oldLen: integer;
begin
  assert(b # nil, 20);
  oldLen := IrBuf.Length(b);
  Memory(b);
  Access(b, "Get8", "Put8", "i8"); Access(b, "Get16", "Put16", "i16");
  Access(b, "Get32", "Put32", "i32"); Access(b, "Get64", "Put64", "i64");
  Port(b, "8", "i8", "b", "al"); Port(b, "16", "i16", "w", "ax");
  Port(b, "32", "i32", "l", "eax");
  Op(b, "Cli", "", "cli", "~{memory}", ""); Op(b, "Sti", "", "sti", "~{memory}", "");
  Op(b, "Hlt", "", "hlt", "~{memory}", ""); Op(b, "Pause", "", "pause", "~{memory}", "");
  Op(b, "Lgdt", "i64 %a", "lgdt ($0)", "r,~{memory}", "i64 %a");
  Op(b, "Lidt", "i64 %a", "lidt ($0)", "r,~{memory}", "i64 %a");
  Op(b, "Invlpg", "i64 %a", "invlpg ($0)", "r,~{memory}", "i64 %a");
  Head(b, "void", "Ltr", "i32 %s"); L(b, "  %w = trunc i32 %s to i16");
  Asm(b, "", "void", "ltr $0", "r,~{memory}", "i16 %w"); L(b, "  ret void"); L(b, "}");
  Control(b); Msr(b); Tasks(b); Syscalls(b, RtSym.Syscall in defs);
  assert(IrBuf.Length(b) > oldLen, 60)
end Machine;

(*@ purpose: Тип IR для знака сигнатуры RtSym ch; outer -- у внешней функции (p -- ptr), иначе
      у процедуры (p -- i64).
    modifies: s
    example: Ty("p", false, s): s = "i64"
*)
procedure Ty(ch: char; outer: boolean; var s: array of char);
begin
  if ch = "i" then copy("i32", s)
  elsif ch = "l" then copy("i64", s)
  elsif ch = "v" then copy("void", s)
  elsif outer then copy("ptr", s)
  else copy("i64", s)
  end
end Ty;

(*@ purpose: Дописать внешнюю функцию sym номер i из RtSym, которая вызывает процедуру
      @"owner.proc" (Y-2).
    pre 20: (b # nil) & (i >= 0) & (i < RtSym.Count)
    modifies: b^
    example: define ptr @okc_new(i64 %a2) "no-builtins" { %r = call i64 @"KMem.New"(i64 %a2) }
*)
procedure Wrapper(b: IrBuf.Buf; owner, proc: array of char; i: integer);
  var k: integer; sym, sig, t: array RtSym.NameLen of char;
begin
  assert((b # nil) & (i >= 0) & (i < RtSym.Count), 20);
  RtSym.Name(i, sym); RtSym.Sig(i, sig);
  Ty(sig[0], true, t); IrBuf.Str(b, "define "); IrBuf.Str(b, t); IrBuf.Str(b, " @");
  IrBuf.Str(b, sym); IrBuf.Char(b, "(");
  for k := 2 to Strings.Length(sig) - 1 do
    if k > 2 then IrBuf.Str(b, ", ") end;
    Ty(sig[k], true, t); IrBuf.Str(b, t); IrBuf.Str(b, " %a"); IrBuf.Int(b, k)
  end;
  IrBuf.Str(b, ") noredzone "); IrBuf.Char(b, 22X); IrBuf.Str(b, "no-builtins"); IrBuf.Char(b, 22X);
  IrBuf.Str(b, " {"); IrBuf.Ln(b);
  for k := 2 to Strings.Length(sig) - 1 do
    if sig[k] = "p" then
      IrBuf.Str(b, "  %x"); IrBuf.Int(b, k); IrBuf.Str(b, " = ptrtoint ptr %a"); IrBuf.Int(b, k);
      IrBuf.Str(b, " to i64"); IrBuf.Ln(b)
    end
  end;
  Ty(sig[0], false, t);
  if sig[0] = "v" then IrBuf.Str(b, "  call void @") else
    IrBuf.Str(b, "  %r = call "); IrBuf.Str(b, t); IrBuf.Str(b, " @")
  end;
  IrBuf.Char(b, 22X); IrBuf.Str(b, owner); IrBuf.Char(b, "."); IrBuf.Str(b, proc);
  IrBuf.Char(b, 22X);
  IrBuf.Char(b, "(");
  for k := 2 to Strings.Length(sig) - 1 do
    if k > 2 then IrBuf.Str(b, ", ") end;
    Ty(sig[k], false, t); IrBuf.Str(b, t);
    if sig[k] = "p" then IrBuf.Str(b, " %x") else IrBuf.Str(b, " %a") end;
    IrBuf.Int(b, k)
  end;
  IrBuf.Char(b, ")"); IrBuf.Ln(b);
  if sig[0] = "v" then L(b, "  ret void")
  elsif sig[0] = "p" then L(b, "  %q = inttoptr i64 %r to ptr"); L(b, "  ret ptr %q")
  else IrBuf.Str(b, "  ret "); IrBuf.Str(b, t); IrBuf.Str(b, " %r"); IrBuf.Ln(b)
  end;
  L(b, "}")
end Wrapper;

(*@ purpose: Следующая после prev процедура с клаузой symbol из RtSym в списке описаний
      модуля текущего дерева g.c.tree (prev = NoNode -- с начала, first -- первое описание);
      NoNode, если её нет. В sym -- номер функции, в name -- имя процедуры.
    pre 20: (g # nil) & (g.c # nil)
    modifies: sym, name
    example: для модуля KTrap с Trap (symbol: okc_trap) -- узел Trap, sym = 0
*)
procedure Next(g: IrCtx.Gen; first, prev: integer; var sym: integer;
    var name: array of char): integer;
  var result, before: integer; s: array RtSym.NameLen of char;
begin
  assert((g # nil) & (g.c # nil), 20);
  if prev = Ast.NoNode then before := Ast.NoNode; result := first
  else before := prev; result := Ast.Next(g.c.tree, prev)
  end;
  sym := RtSym.NoSym;
  (*@ invariant -: среди описаний до result нет процедур с клаузой symbol после prev
      variant: Ast.Count(g.c.tree) - result
  *)
  while (result # Ast.NoNode) & (sym = RtSym.NoSym) do
    if (Ast.Kind(g.c.tree, result) = Ast.NProcDecl) & (before # Ast.NoNode)
        & ModKind.Symbol(g.c.tree, before, result, s) then
      sym := RtSym.Find(s)
    end;
    if sym = RtSym.NoSym then before := result; result := Ast.Next(g.c.tree, result) end
  end;
  if (result # Ast.NoNode) & (Ast.StringLength(g.c.tree, Ast.Str(g.c.tree, result)) < len(name))
  then
    Ast.GetString(g.c.tree, Ast.Str(g.c.tree, result), name)
  end;
  return result
end Next;

(*@ purpose: Номера функций RtSym, которые определяет модуль root текущего дерева (Y-2).
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    modifies: -
    example: для модуля KTrap -- {0, 1}
*)
procedure Defined*(g: IrCtx.Gen; root: integer): set;
  var result: set; n, sym: integer; name: array NameLen of char;
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  result := {};
  if ModKind.IsSystem(g.c.tree, root) then
    n := Next(g, Ast.Child(g.c.tree, root, 1), Ast.NoNode, sym, name);
    (*@ invariant -: result -- функции процедур до n
        variant: Ast.Count(g.c.tree) - n
    *)
    while n # Ast.NoNode do
      incl(result, sym); n := Next(g, Ast.Child(g.c.tree, root, 1), n, sym, name)
    end
  end;
  return result
end Defined;

(*@ purpose: Дописать в prog внешние функции процедур с клаузой symbol модуля root текущего
      дерева (Y-2), если модуль вида system.
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    modifies: prog^
    example: define ptr @okc_new(i64 %a2) { ... }
*)
procedure Symbols*(g: IrCtx.Gen; root: integer; prog: IrBuf.Buf);
  var n, sym: integer; name: array NameLen of char;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  if ModKind.IsSystem(g.c.tree, root) then
    n := Next(g, Ast.Child(g.c.tree, root, 1), Ast.NoNode, sym, name);
    (*@ invariant -: функции процедур до n записаны
        variant: Ast.Count(g.c.tree) - n
    *)
    while n # Ast.NoNode do
      Wrapper(prog, g.modName, name, sym); n := Next(g, Ast.Child(g.c.tree, root, 1), n, sym, name)
    end
  end
end Symbols;

(*@ purpose: Дописать в prog вход обработчика прерывания -- процедуры n с именем name модуля
      g.modName (Y-4): функцию x86_intrcc, которая вызывает процедуру с адресом кадра и кодом
      ошибки (столько параметров, сколько у процедуры: 0, 1 или 2).
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NProcDecl)
    modifies: prog^
    example: define internal x86_intrcc void @"KTimer.Tick.%intr"(ptr byval([5 x i64]) %f) ...
*)
procedure Entry(g: IrCtx.Gen; n: integer; name: array of char; prog: IrBuf.Buf);
  var m, p: integer;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, n) & (Ast.Kind(g.c.tree, n) = Ast.NProcDecl), 21);
  m := 0; p := Ast.Child(g.c.tree, n, 0);
  (*@ invariant -: m -- число параметров до p
      variant: n - p
  *)
  while (p # Ast.NoNode) & (p < n) do
    if Ast.Kind(g.c.tree, p) = Ast.NParam then inc(m) end;
    p := Ast.Next(g.c.tree, p)
  end;
  IrBuf.Str(prog, "define internal x86_intrcc void @"); IrBuf.Char(prog, 22X);
  IrBuf.Str(prog, g.modName); IrBuf.Char(prog, "."); IrBuf.Str(prog, name);
  IrBuf.Str(prog, ".%intr"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, "(ptr byval([5 x i64]) %f");
  if m = 2 then IrBuf.Str(prog, ", i64 %c") end;
  IrBuf.Str(prog, ") noredzone "); IrBuf.Char(prog, 22X); IrBuf.Str(prog, "no-builtins");
  IrBuf.Char(prog, 22X); IrBuf.Char(prog, " "); IrBuf.Char(prog, 22X);
  IrBuf.Str(prog, "stackrealign"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, " {"); IrBuf.Ln(prog);
  L(prog, "  %a = ptrtoint ptr %f to i64");
  IrBuf.Str(prog, "  call void @"); IrBuf.Char(prog, 22X); IrBuf.Str(prog, g.modName);
  IrBuf.Char(prog, "."); IrBuf.Str(prog, name); IrBuf.Char(prog, 22X); IrBuf.Char(prog, "(");
  if m >= 1 then IrBuf.Str(prog, "i64 %a") end;
  if m = 2 then IrBuf.Str(prog, ", i64 %c") end;
  IrBuf.Char(prog, ")"); IrBuf.Ln(prog);
  L(prog, "  ret void"); L(prog, "}")
end Entry;

(*@ purpose: Дописать в prog входы обработчиков прерываний модуля root текущего дерева (Y-4),
      если модуль вида system.
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    modifies: prog^
    example: для KTimer с procedure Tick (interrupt) -- @"KTimer.Tick.%intr"
*)
procedure Interrupts*(g: IrCtx.Gen; root: integer; prog: IrBuf.Buf);
  var n, prev: integer; name: array NameLen of char;
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  if ModKind.IsSystem(g.c.tree, root) then
    prev := Ast.NoNode; n := Ast.Child(g.c.tree, root, 1);
    (*@ invariant -: входы обработчиков до n записаны
        variant: Ast.Count(g.c.tree) - n
    *)
    while n # Ast.NoNode do
      if (Ast.Kind(g.c.tree, n) = Ast.NProcDecl) & (prev # Ast.NoNode)
          & ModKind.Interrupt(g.c.tree, prev, n)
          & (Ast.StringLength(g.c.tree, Ast.Str(g.c.tree, n)) < len(name)) then
        Ast.GetString(g.c.tree, Ast.Str(g.c.tree, n), name); Entry(g, n, name, prog)
      end;
      prev := n; n := Ast.Next(g.c.tree, n)
    end
  end
end Interrupts;

(*@ purpose: Отметить в g, что текущий модуль root -- вида system (Y-3: "no-builtins").
    pre 20: (g # nil) & (g.c # nil)
    pre 21: Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule)
    modifies: g^
    example: Mark(g, root) для KCopy -- g.system
*)
procedure Mark*(g: IrCtx.Gen; root: integer);
begin
  assert((g # nil) & (g.c # nil), 20);
  assert(Ast.IsNode(g.c.tree, root) & (Ast.Kind(g.c.tree, root) = Ast.NModule), 21);
  g.system := ModKind.IsSystem(g.c.tree, root)
end Mark;

(*@ purpose: Начало файла IR (IrPrelude.Write) без объявлений функций рантайма из skip.
    pre 20: (g # nil) & (g.c # nil) & (prog # nil)
    modifies: prog^
    example: Prelude(g, {}, prog) -- как IrPrelude.Write
*)
procedure Prelude*(g: IrCtx.Gen; skip: set; prog: IrBuf.Buf);
begin
  assert((g # nil) & (g.c # nil) & (prog # nil), 20);
  IrPrelude.Write(prog, g.c.types, skip)
end Prelude;

end IrSystem.
