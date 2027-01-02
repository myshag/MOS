(*@ module: IrPrelude
    kind: lib
    purpose: Неизменное начало каждого файла IR: раскладка данных, объявления рантайма и
      встроенных функций LLVM, вспомогательные функции div, mod, ash и диапазона множества
      (docs/IR.md).
    note: Раскладка "e-i64:64" отличается от умолчаний LLVM только выравниванием i64 на 8.
      clang заменяет её раскладкой целевой платформы, но по ней LLVM при разборе выравнивает
      чтения и записи без align: без неё i64 выровнен на 4, и на RISC-V каждое чтение
      longint -- четыре команды вместо одной (docs/CPU.md, раздел 2).
      div и mod округляют к минус бесконечности; делитель -1 обрабатывается отдельно
      (в LLVM sdiv минимального значения на -1 не определён); проверку делителя на 0 делает
      вызывающий код. ash сдвигает на 32 и больше с результатом 0 или -1. range(a, b) --
      множество a..b, пустое при a > b; элементы вне 0..31 отбрасываются. strcmp(a, na, b, nb)
      сравнивает строки Оберона (до 0X или конца массива) как Strings.Compare; copy(src, ns,
      dst, nd, модуль, строка) -- встроенная copy с ловушкой 6, если строка не помещается.
      Снаружи код зависит только от @okc_trap, @okc_new, @okc_gcnew, @okc_xnew, @okc_dispose и
      @okc_halt.
      Write дописывает и описания типов записей программы (IrType.DefineAll).
*)
module IrPrelude;

import IrBuf, IrType, Types;

(*@ purpose: Дописать строку text с переводом строки.
    pre 20: b # nil
    modifies: b^
*)
procedure L(b: IrBuf.Buf; text: array of char);
begin
  assert(b # nil, 20);
  IrBuf.Str(b, text); IrBuf.Ln(b)
end L;

(*@ purpose: Дописать строку target datalayout (раскладка данных, см. note модуля).
    pre 20: b # nil
    modifies: b^
*)
procedure Layout(b: IrBuf.Buf);
begin
  assert(b # nil, 20);
  L(b, 'target datalayout = "e-i64:64"')
end Layout;

(*@ purpose: Дописать объявления функций рантайма и встроенных функций LLVM; функции
      функции рантайма, номера которых (RtSym) в skip, определяет сама программа (Y-2) -- их
      объявления не пишутся; если программа сама даёт okc_svc_serve (ядро MOS), признак
      @okc_svc_entry -- её переменная.
    pre 20: b # nil
    modifies: b^
*)
procedure Decls(b: IrBuf.Buf; skip: set);
begin
  assert(b # nil, 20);
  if ~(0 in skip) then L(b, "declare void @okc_trap(i32, i32, ptr, i32) noreturn cold") end;
  if ~(1 in skip) then L(b, "declare void @okc_halt(i32) noreturn") end;
  if ~(2 in skip) then L(b, "declare ptr @okc_new(i64)") end;
  if ~(3 in skip) then L(b, "declare ptr @okc_xnew(i64, ptr)") end;
  if ~(4 in skip) then L(b, "declare void @okc_dispose(ptr)") end;
  if ~(8 in skip) then L(b, "declare ptr @okc_gcnew(i64, ptr, ptr)") end;
  if ~(9 in skip) then L(b, "declare void @okc_spawn(ptr, ptr)") end;
  if ~(11 in skip) then L(b, "declare ptr @okc_channel(ptr)") end;
  if ~(12 in skip) then L(b, "declare ptr @okc_peer(ptr)") end;
  if ~(13 in skip) then L(b, "declare void @okc_close(ptr)") end;
  if ~(14 in skip) then L(b, "declare void @okc_send(ptr, i32, ptr, ptr, i32)") end;
  if ~(15 in skip) then L(b, "declare ptr @okc_receive(ptr, i32, ptr, i32)") end;
  if ~(16 in skip) then L(b, "declare i32 @okc_closed(ptr, ptr, i32)") end;
  if ~(17 in skip) then L(b, "declare i32 @okc_select(i32, ptr, ptr, ptr, i32)") end;
  if ~(18 in skip) then L(b, "declare ptr @okc_connect(ptr, ptr, i64, ptr, i32)") end;
  if ~(19 in skip) then L(b, "declare ptr @okc_accept(ptr, ptr, i64, ptr, i32)") end;
  if ~(22 in skip) then L(b, "declare ptr @okc_svc_call(ptr, i32, ptr, ptr, i32)") end;
  if ~(23 in skip) then L(b, "declare void @okc_svc_serve(ptr)");
    L(b, "@okc_svc_entry = external global i32")
  else L(b, "@okc_svc_entry = internal global i32 0")
  end;
  L(b, "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)");
  L(b, "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)");
  L(b, "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)");
  L(b, "declare float @llvm.floor.f32(float)");
  L(b, "declare double @llvm.floor.f64(double)");
  L(b, "declare float @llvm.fabs.f32(float)");
  L(b, "declare double @llvm.fabs.f64(double)");
  L(b, "declare i64 @llvm.fptosi.sat.i64.f32(float)");
  L(b, "declare i64 @llvm.fptosi.sat.i64.f64(double)");
  L(b, "declare i32 @llvm.fptosi.sat.i32.f32(float)");
  L(b, "declare i32 @llvm.fptosi.sat.i32.f64(double)");
  L(b, "declare i32 @llvm.abs.i32(i32, i1)");
  L(b, "declare i64 @llvm.abs.i64(i64, i1)");
end Decls;

(*@ purpose: Дописать div и mod для i32.
    pre 20: b # nil
    modifies: b^
*)
procedure Div32(b: IrBuf.Buf);
begin
  assert(b # nil, 20);
  L(b, "define internal i32 @okc.div.i32(i32 %x, i32 %y) alwaysinline noredzone {");
  L(b, "  %m = icmp eq i32 %y, -1");
  L(b, "  br i1 %m, label %neg, label %go");
  L(b, "neg:");
  L(b, "  %n = sub i32 0, %x");
  L(b, "  ret i32 %n");
  L(b, "go:");
  L(b, "  %q = sdiv i32 %x, %y");
  L(b, "  %r = srem i32 %x, %y");
  L(b, "  %nz = icmp ne i32 %r, 0");
  L(b, "  %sx = xor i32 %r, %y");
  L(b, "  %ng = icmp slt i32 %sx, 0");
  L(b, "  %adj = and i1 %nz, %ng");
  L(b, "  %a = zext i1 %adj to i32");
  L(b, "  %res = sub i32 %q, %a");
  L(b, "  ret i32 %res");
  L(b, "}");
  L(b, "define internal i32 @okc.mod.i32(i32 %x, i32 %y) alwaysinline noredzone {");
  L(b, "  %m = icmp eq i32 %y, -1");
  L(b, "  br i1 %m, label %zero, label %go");
  L(b, "zero:");
  L(b, "  ret i32 0");
  L(b, "go:");
  L(b, "  %r = srem i32 %x, %y");
  L(b, "  %nz = icmp ne i32 %r, 0");
  L(b, "  %sx = xor i32 %r, %y");
  L(b, "  %ng = icmp slt i32 %sx, 0");
  L(b, "  %adj = and i1 %nz, %ng");
  L(b, "  %ry = add i32 %r, %y");
  L(b, "  %res = select i1 %adj, i32 %ry, i32 %r");
  L(b, "  ret i32 %res");
  L(b, "}");
end Div32;

(*@ purpose: Дописать div и mod для i64.
    pre 20: b # nil
    modifies: b^
*)
procedure Div64(b: IrBuf.Buf);
begin
  assert(b # nil, 20);
  L(b, "define internal i64 @okc.div.i64(i64 %x, i64 %y) alwaysinline noredzone {");
  L(b, "  %m = icmp eq i64 %y, -1");
  L(b, "  br i1 %m, label %neg, label %go");
  L(b, "neg:");
  L(b, "  %n = sub i64 0, %x");
  L(b, "  ret i64 %n");
  L(b, "go:");
  L(b, "  %q = sdiv i64 %x, %y");
  L(b, "  %r = srem i64 %x, %y");
  L(b, "  %nz = icmp ne i64 %r, 0");
  L(b, "  %sx = xor i64 %r, %y");
  L(b, "  %ng = icmp slt i64 %sx, 0");
  L(b, "  %adj = and i1 %nz, %ng");
  L(b, "  %a = zext i1 %adj to i64");
  L(b, "  %res = sub i64 %q, %a");
  L(b, "  ret i64 %res");
  L(b, "}");
  L(b, "define internal i64 @okc.mod.i64(i64 %x, i64 %y) alwaysinline noredzone {");
  L(b, "  %m = icmp eq i64 %y, -1");
  L(b, "  br i1 %m, label %zero, label %go");
  L(b, "zero:");
  L(b, "  ret i64 0");
  L(b, "go:");
  L(b, "  %r = srem i64 %x, %y");
  L(b, "  %nz = icmp ne i64 %r, 0");
  L(b, "  %sx = xor i64 %r, %y");
  L(b, "  %ng = icmp slt i64 %sx, 0");
  L(b, "  %adj = and i1 %nz, %ng");
  L(b, "  %ry = add i64 %r, %y");
  L(b, "  %res = select i1 %adj, i64 %ry, i64 %r");
  L(b, "  ret i64 %res");
  L(b, "}");
end Div64;

(*@ purpose: Дописать ash и range.
    pre 20: b # nil
    modifies: b^
*)
procedure Bits(b: IrBuf.Buf);
begin
  assert(b # nil, 20);
  L(b, "define internal i32 @okc.ash.i32(i32 %x, i32 %n) alwaysinline noredzone {");
  L(b, "  %neg = icmp slt i32 %n, 0");
  L(b, "  br i1 %neg, label %right, label %left");
  L(b, "left:");
  L(b, "  %big = icmp sge i32 %n, 32");
  L(b, "  %s = shl i32 %x, %n");
  L(b, "  %v = select i1 %big, i32 0, i32 %s");
  L(b, "  ret i32 %v");
  L(b, "right:");
  L(b, "  %m = sub i32 0, %n");
  L(b, "  %c = icmp ugt i32 %m, 31");
  L(b, "  %k = select i1 %c, i32 31, i32 %m");
  L(b, "  %w = ashr i32 %x, %k");
  L(b, "  ret i32 %w");
  L(b, "}");
  L(b, "define internal i32 @okc.range(i32 %a, i32 %b) alwaysinline noredzone {");
  L(b, "  %an = icmp slt i32 %a, 0");
  L(b, "  %a1 = select i1 %an, i32 0, i32 %a");
  L(b, "  %bb = icmp sgt i32 %b, 31");
  L(b, "  %b1 = select i1 %bb, i32 31, i32 %b");
  L(b, "  %e = icmp sgt i32 %a1, %b1");
  L(b, "  %lo = shl i32 -1, %a1");
  L(b, "  %d = sub i32 31, %b1");
  L(b, "  %hi = lshr i32 -1, %d");
  L(b, "  %m = and i32 %lo, %hi");
  L(b, "  %r = select i1 %e, i32 0, i32 %m");
  L(b, "  ret i32 %r");
  L(b, "}");
end Bits;

(*@ purpose: Дописать сравнение строк okc.strcmp.
    pre 20: b # nil
    modifies: b^
*)
procedure Strs(b: IrBuf.Buf);
begin
  assert(b # nil, 20);
  L(b, "define internal i32 @okc.strcmp(ptr %a, i64 %na, ptr %b, i64 %nb) noredzone {");
  L(b, "entry:");
  L(b, "  br label %loop");
  L(b, "loop:");
  L(b, "  %i = phi i64 [ 0, %entry ], [ %i1, %next ]");
  L(b, "  %ia = icmp ult i64 %i, %na");
  L(b, "  br i1 %ia, label %la, label %ga");
  L(b, "la:");
  L(b, "  %pa = getelementptr i8, ptr %a, i64 %i");
  L(b, "  %xa = load i8, ptr %pa");
  L(b, "  br label %ga");
  L(b, "ga:");
  L(b, "  %x = phi i8 [ %xa, %la ], [ 0, %loop ]");
  L(b, "  %ib = icmp ult i64 %i, %nb");
  L(b, "  br i1 %ib, label %lb, label %gb");
  L(b, "lb:");
  L(b, "  %pb = getelementptr i8, ptr %b, i64 %i");
  L(b, "  %yb = load i8, ptr %pb");
  L(b, "  br label %gb");
  L(b, "gb:");
  L(b, "  %y = phi i8 [ %yb, %lb ], [ 0, %ga ]");
  L(b, "  %xe = zext i8 %x to i32");
  L(b, "  %ye = zext i8 %y to i32");
  L(b, "  %ne = icmp ne i32 %xe, %ye");
  L(b, "  %z = icmp eq i32 %xe, 0");
  L(b, "  %stop = or i1 %ne, %z");
  L(b, "  br i1 %stop, label %done, label %next");
  L(b, "next:");
  L(b, "  %i1 = add i64 %i, 1");
  L(b, "  br label %loop");
  L(b, "done:");
  L(b, "  %d = sub i32 %xe, %ye");
  L(b, "  ret i32 %d");
  L(b, "}");
end Strs;

(*@ purpose: Дописать длину строки okc.strlen и копирование okc.copy.
    pre 20: b # nil
    modifies: b^
*)
procedure Copy(b: IrBuf.Buf);
begin
  assert(b # nil, 20);
  L(b, "define internal i64 @okc.strlen(ptr %s, i64 %n) noredzone {");
  L(b, "entry:");
  L(b, "  br label %loop");
  L(b, "loop:");
  L(b, "  %i = phi i64 [ 0, %entry ], [ %i1, %next ]");
  L(b, "  %in = icmp ult i64 %i, %n");
  L(b, "  br i1 %in, label %look, label %done");
  L(b, "look:");
  L(b, "  %p = getelementptr i8, ptr %s, i64 %i");
  L(b, "  %c = load i8, ptr %p");
  L(b, "  %z = icmp eq i8 %c, 0");
  L(b, "  br i1 %z, label %done, label %next");
  L(b, "next:");
  L(b, "  %i1 = add i64 %i, 1");
  L(b, "  br label %loop");
  L(b, "done:");
  L(b, "  ret i64 %i");
  L(b, "}");
  IrBuf.Str(b, "define internal void @okc.copy(ptr %src, i64 %ns, ");
  L(b, "ptr %dst, i64 %nd, ptr %mod, i32 %line) noredzone {");
  L(b, "entry:");
  L(b, "  %n = call i64 @okc.strlen(ptr %src, i64 %ns)");
  L(b, "  %fit = icmp ult i64 %n, %nd");
  L(b, "  br i1 %fit, label %ok, label %bad");
  L(b, "bad:");
  L(b, "  call void @okc_trap(i32 6, i32 0, ptr %mod, i32 %line)");
  L(b, "  unreachable");
  L(b, "ok:");
  L(b, "  call void @llvm.memmove.p0.p0.i64(ptr %dst, ptr %src, i64 %n, i1 false)");
  L(b, "  %e = getelementptr i8, ptr %dst, i64 %n");
  L(b, "  store i8 0, ptr %e");
  L(b, "  ret void");
  L(b, "}");
end Copy;

(*@ purpose: Дописать начало файла IR: раскладку данных, объявления (кроме функций рантайма с
      номерами из skip, см. Decls), вспомогательные функции и, если t # nil, описания типов
      записей из t.
    pre 20: b # nil
    post 60: IrBuf.Length(b) > oldLen
    old oldLen: IrBuf.Length(b)
    modifies: b^
    example: Write(b, nil, {}) дописывает target datalayout, объявление @okc_trap и
      определение @okc.div.i32
*)
procedure Write*(b: IrBuf.Buf; t: Types.Table; skip: set);
  var oldLen: integer;
begin
  assert(b # nil, 20);
  oldLen := IrBuf.Length(b);
  Layout(b); Decls(b, skip); Div32(b); Div64(b); Bits(b); Strs(b); Copy(b);
  if t # nil then IrType.DefineAll(b, t, 1) end;
  assert(IrBuf.Length(b) > oldLen, 60)
end Write;

end IrPrelude.
