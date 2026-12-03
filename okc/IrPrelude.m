(*@ module: IrPrelude
    kind: lib
    purpose: Неизменное начало каждого файла IR: объявления рантайма и встроенных функций
      LLVM, вспомогательные функции div, mod, ash и диапазона множества (docs/IR.md).
    note: div и mod округляют к минус бесконечности; делитель -1 обрабатывается отдельно
      (в LLVM sdiv минимального значения на -1 не определён); проверку делителя на 0 делает
      вызывающий код. ash сдвигает на 32 и больше с результатом 0 или -1. range(a, b) --
      множество a..b, пустое при a > b; элементы вне 0..31 отбрасываются.
*)
module IrPrelude;

import IrBuf;

(*@ purpose: Дописать строку text с переводом строки.
    pre 20: b # nil
    modifies: b^
*)
procedure L(b: IrBuf.Buf; text: array of char);
begin
  assert(b # nil, 20);
  IrBuf.Str(b, text); IrBuf.Ln(b)
end L;

(*@ purpose: Дописать объявления функций рантайма и встроенных функций LLVM.
    pre 20: b # nil
    modifies: b^
*)
procedure Decls(b: IrBuf.Buf);
begin
  assert(b # nil, 20);
  L(b, "declare void @okc_trap(i32, i32, ptr, i32) noreturn cold");
  L(b, "declare void @okc_halt(i32) noreturn");
  L(b, "declare ptr @okc_new(i64)");
  L(b, "declare i32 @okc_strcmp(ptr, i64, ptr, i64)");
  L(b, "declare void @okc_copy(ptr, i64, ptr, i64, ptr, i32)");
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
  L(b, "define internal i32 @okc.div.i32(i32 %x, i32 %y) alwaysinline {");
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
  L(b, "define internal i32 @okc.mod.i32(i32 %x, i32 %y) alwaysinline {");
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
  L(b, "define internal i64 @okc.div.i64(i64 %x, i64 %y) alwaysinline {");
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
  L(b, "define internal i64 @okc.mod.i64(i64 %x, i64 %y) alwaysinline {");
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
  L(b, "define internal i32 @okc.ash.i32(i32 %x, i32 %n) alwaysinline {");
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
  L(b, "define internal i32 @okc.range(i32 %a, i32 %b) alwaysinline {");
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

(*@ purpose: Дописать начало файла IR.
    pre 20: b # nil
    post 60: IrBuf.Length(b) > oldLen
    old oldLen: IrBuf.Length(b)
    modifies: b^
    example: Write(b) дописывает объявление @okc_trap и определение @okc.div.i32
*)
procedure Write*(b: IrBuf.Buf);
  var oldLen: integer;
begin
  assert(b # nil, 20);
  oldLen := IrBuf.Length(b);
  Decls(b); Div32(b); Div64(b); Bits(b);
  assert(IrBuf.Length(b) > oldLen, 60)
end Write;

end IrPrelude.
