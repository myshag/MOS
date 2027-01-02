# Компилятор okc. Модули перечисляются в порядке зависимостей.
# -j0: без JIT. С JIT тест ParseExprTest падает с segfault (ошибка JIT в obc, зависит от
# размера кода); интерпретатор работает.
OBC = obc -rsb -j0
BUILD = build

TESTS = DiagTest ScanTest AnnotTest AstTest PStateTest AstShowTest ParseExprTest ParseTypeTest ParseStmtTest ParseDeclTest LintContractTest LintModuleTest LintNamesTest LintFrameTest LintSizeTest LintTextTest NamesTest TypesTest TypeRelTest SymbolsTest SemTest PredefTest CheckOpsTest CheckExprTest CheckTypeTest CheckStmtTest CheckDeclTest SemaTest IrBufTest IrTypeTest IrPreludeTest StdLibTest

.PHONY: test clean lint all e2e bootstrap bench

$(BUILD):
	mkdir -p $(BUILD)

$(BUILD)/DiagTest: Diag.m DiagTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o DiagTest $(addprefix ../,$^)

$(BUILD)/ScanTest: Diag.m Scan.m ScanTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o ScanTest $(addprefix ../,$^)

$(BUILD)/AnnotTest: Diag.m Annot.m AnnotTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o AnnotTest $(addprefix ../,$^)

$(BUILD)/AstTest: Ast.m AstTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o AstTest $(addprefix ../,$^)

$(BUILD)/PStateTest: Diag.m Scan.m Ast.m PState.m PStateTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o PStateTest $(addprefix ../,$^)

$(BUILD)/AstShowTest: Diag.m Scan.m Ast.m AstShow.m AstShowTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o AstShowTest $(addprefix ../,$^)

$(BUILD)/ParseExprTest: Diag.m Scan.m Ast.m AstShow.m PState.m ParseExpr.m ParseExprTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o ParseExprTest $(addprefix ../,$^)

$(BUILD)/ParseTypeTest: Diag.m Scan.m Ast.m AstShow.m PState.m ParseExpr.m ParseType.m ParseTypeTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o ParseTypeTest $(addprefix ../,$^)

$(BUILD)/ParseStmtTest: Diag.m Scan.m Ast.m AstShow.m PState.m ParseExpr.m ParseStmt.m ParseStmtTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o ParseStmtTest $(addprefix ../,$^)

$(BUILD)/ParseDeclTest: Diag.m Scan.m Ast.m AstShow.m PState.m ParseExpr.m ParseType.m ParseStmt.m ParseDecl.m ParseDeclTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o ParseDeclTest $(addprefix ../,$^)

$(BUILD)/LintContractTest: Diag.m Scan.m Annot.m Ast.m AstShow.m PState.m ParseExpr.m ParseType.m ParseStmt.m ParseDecl.m LintContract.m LintTask.m LintService.m LintModule.m LintContractTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o LintContractTest $(addprefix ../,$^)

$(BUILD)/LintModuleTest: Diag.m Scan.m Annot.m Ast.m AstShow.m PState.m ParseExpr.m ParseType.m ParseStmt.m ParseDecl.m LintContract.m LintTask.m LintService.m LintModule.m LintModuleTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o LintModuleTest $(addprefix ../,$^)

$(BUILD)/LintNamesTest: Diag.m Scan.m Annot.m Ast.m AstShow.m PState.m ParseExpr.m ParseType.m ParseStmt.m ParseDecl.m LintContract.m LintTask.m LintService.m LintModule.m LintNames.m LintNamesTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o LintNamesTest $(addprefix ../,$^)

$(BUILD)/LintFrameTest: Diag.m Scan.m Annot.m Ast.m AstShow.m PState.m ParseExpr.m ParseType.m ParseStmt.m ParseDecl.m LintContract.m LintNames.m LintFrame.m LintFrameTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o LintFrameTest $(addprefix ../,$^)

$(BUILD)/LintSizeTest: Diag.m Scan.m Ast.m AstShow.m PState.m ParseExpr.m ParseType.m ParseStmt.m ParseDecl.m LintSize.m LintSizeTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o LintSizeTest $(addprefix ../,$^)

$(BUILD)/LintTextTest: Diag.m LintText.m LintTextTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o LintTextTest $(addprefix ../,$^)

$(BUILD)/NamesTest: Names.m NamesTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o NamesTest $(addprefix ../,$^)

$(BUILD)/TypesTest: Types.m TypesTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o TypesTest $(addprefix ../,$^)

$(BUILD)/TypeRelTest: Types.m TypeRel.m TypeRelTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o TypeRelTest $(addprefix ../,$^)

$(BUILD)/SymbolsTest: Symbols.m SymbolsTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o SymbolsTest $(addprefix ../,$^)

$(BUILD)/SemTest: Sem.m SemTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o SemTest $(addprefix ../,$^)

$(BUILD)/PredefTest: Names.m Types.m Symbols.m Predef.m PredefTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o PredefTest $(addprefix ../,$^)

$(BUILD)/CheckOpsTest: Types.m TypeRel.m Diag.m Scan.m CheckOps.m CheckOpsTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o CheckOpsTest $(addprefix ../,$^)

$(BUILD)/SemaTest: Names.m Types.m TypeRel.m Symbols.m Sem.m Diag.m Scan.m Annot.m Ast.m PState.m ParseExpr.m ParseType.m ParseStmt.m ParseDecl.m Predef.m CheckCtx.m CheckAccess.m CheckOps.m CheckArg.m CheckFunc.m CheckProc.m CheckChan.m CheckBuiltin.m CheckAtom.m CheckOpNode.m CheckSig.m CheckCall.m CheckExpr.m CheckContract.m CheckType.m CheckSimple.m CheckCase.m CheckFor.m CheckTask.m CheckStmt.m CheckData.m CheckTypeDecl.m CheckProcDecl.m CheckLinear.m CheckBody.m RtSym.m ModKind.m CheckSystem.m CheckService.m CheckDecl.m StdText.m Unit.m Sema.m SemaTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o SemaTest $(addprefix ../,$^)

$(BUILD)/IrBufTest: IrBuf.m IrBufTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o IrBufTest $(addprefix ../,$^)

$(BUILD)/IrTypeTest: Types.m IrBuf.m IrType.m IrTypeTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o IrTypeTest $(addprefix ../,$^)

$(BUILD)/IrPreludeTest: Types.m IrBuf.m IrType.m IrPrelude.m IrPreludeTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o IrPreludeTest $(addprefix ../,$^)

OKC_SRC = Names.m Types.m TypeRel.m Symbols.m Sem.m Diag.m Scan.m Annot.m Ast.m PState.m ParseExpr.m ParseType.m ParseStmt.m ParseDecl.m Predef.m CheckCtx.m CheckAccess.m CheckOps.m CheckArg.m CheckFunc.m CheckProc.m CheckChan.m CheckBuiltin.m CheckAtom.m CheckOpNode.m CheckSig.m CheckCall.m CheckExpr.m CheckContract.m CheckType.m CheckSimple.m CheckCase.m CheckFor.m CheckTask.m CheckStmt.m CheckData.m CheckTypeDecl.m CheckProcDecl.m CheckLinear.m CheckBody.m RtSym.m ModKind.m CheckSystem.m CheckService.m CheckDecl.m StdText.m Unit.m Sema.m AstShow.m LintContract.m LintTask.m LintService.m LintModule.m LintNames.m LintFrame.m LintSize.m LintText.m LintRules.m Lint.m IrBuf.m IrType.m IrPrelude.m IrCtx.m IrGc.m IrLoc.m IrOps.m IrLit.m IrShare.m IrCall.m IrNode.m IrLinear.m IrLayout.m IrChan.m IrBuiltin.m IrExpr.m IrTask.m IrSimple.m IrStmt.m IrProc.m IrModule.m IrService.m IrSystem.m IrProgram.m OkcIo.m Okc.m

# Чистые стандартные модули на Обероне-К: заменяют реализации рантайма C.
STD = std/Strings.m std/Bit.m std/Conv.m

$(BUILD)/okc: $(OKC_SRC) | $(BUILD)
	cd $(BUILD) && $(OBC) -o okc $(addprefix ../,$^)

# Сквозная проверка генератора: тесты, собранные obc и okc + clang, ведут себя одинаково;
# второй проход -- со стандартными модулями std/*.m вместо рантайма C; затем программы
# xtest/*.m с тем, чего нет в obc (обменная куча), и системы процессов xtest/sys/*.sys
# сверяются с ожидаемым выводом.
e2e: $(BUILD)/okc
	sh e2e.sh
	sh e2e.sh $(BUILD)/okc "$(STD)"
	sh xtest.sh $(BUILD)/okc

# Пускач системы процессов (docs/IR.md, раздел 8).
$(BUILD)/okcsys: rt/okcsys.c rt/okcx.c rt/okcnet.c | $(BUILD)
	clang -O2 -Wall -Wno-unused-function -o $@ rt/okcsys.c

# Раскрутка: okc, собранный okc (со стандартными модулями std/*.m), даёт тот же IR, что okc,
# собранный obc; так же -- okc, у которого память ведёт точный сборщик kernel/KGc.m вместо
# Boehm GC.
bootstrap: $(BUILD)/okc
	$(BUILD)/okc build $(BUILD)/okc1.ll $(OKC_SRC) $(STD)
	clang -O2 -w $(BUILD)/okc1.ll rt/okcrt.c -l:libgc.so.1 -lm -o $(BUILD)/okc1
	$(BUILD)/okc1 build $(BUILD)/okc2.ll $(OKC_SRC) $(STD)
	cmp $(BUILD)/okc1.ll $(BUILD)/okc2.ll
	@echo "bootstrap: okc1.ll = okc2.ll"
	$(BUILD)/okc build $(BUILD)/okcgc.ll ../kernel/KGc.m xtest/gc/KMem.m $(OKC_SRC) $(STD)
	clang -O2 -w $(BUILD)/okcgc.ll rt/okcrt.c -l:libgc.so.1 -lm -o $(BUILD)/okcgc
	$(BUILD)/okcgc build $(BUILD)/okc3.ll $(OKC_SRC) $(STD)
	cmp $(BUILD)/okc1.ll $(BUILD)/okc3.ll
	@echo "bootstrap: okc with the precise collector (kernel/KGc.m) gives the same okc1.ll"

# Замеры для docs/CPU.md (раздел 11): цена проверок (okc компилирует сам себя без проверок
# разных видов; время и, если есть valgrind, число инструкций) и обмен сообщениями задач и
# процессов. Около двух минут; BENCH_RUNS -- число прогонов для времени, BENCH_VG=0 -- без
# valgrind.
bench: $(BUILD)/okc
	sh bench.sh $(BUILD)/okc "$(OKC_SRC) $(STD)"

# Линтер проверяет сам проект.
lint: $(BUILD)/okc
	$(BUILD)/okc check *.m $(STD) xtest/*.m xtest/sys/*.m ../examples/*.m
	$(BUILD)/okc check xtest/sys/v2/*.m
	$(BUILD)/okc check std/Strings.m std/Deploy.m xtest/deploy/*.m
	$(BUILD)/okc check xtest/low/*.m
	$(BUILD)/okc check bench/*.m
	$(BUILD)/okc check ../kernel/KGc.m ../kernel/KXMem.m ../kernel/KIdle.m ../kernel/KXHeap.m ../kernel/KTask.m \
	  ../kernel/KChan.m ../kernel/KSvc.m ../kernel/KFrame.m ../kernel/KVm.m xtest/gc/*.m
	$(BUILD)/okc check ../kernel/*.m ../kernel/test/*.m ../kernel/test/proc/*.m
	$(BUILD)/okc check ../kernel/user/*.m ../kernel/KTrap.m ../kernel/KGc.m ../kernel/KTask.m \
	  ../kernel/KXMem.m ../kernel/KXHeap.m ../kernel/KVirtio.m ../kernel/test/drv/*.m

# Каждый тест запускается отдельно, чтобы был виден результат всех.
test: $(addprefix $(BUILD)/,$(TESTS))
	@fail=0; for t in $(TESTS); do $(BUILD)/$$t || fail=1; done; exit $$fail

clean:
	rm -rf $(BUILD)

$(BUILD)/CheckExprTest: Names.m Types.m TypeRel.m Symbols.m Sem.m Diag.m Scan.m Ast.m PState.m ParseExpr.m Predef.m CheckCtx.m CheckAccess.m CheckOps.m CheckArg.m CheckFunc.m CheckProc.m CheckChan.m CheckBuiltin.m CheckAtom.m CheckOpNode.m CheckSig.m CheckCall.m CheckExpr.m CheckExprTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o CheckExprTest $(addprefix ../,$^)

$(BUILD)/CheckTypeTest: Names.m Types.m TypeRel.m Symbols.m Sem.m Diag.m Scan.m Ast.m PState.m ParseExpr.m ParseType.m Predef.m CheckCtx.m CheckAccess.m CheckOps.m CheckArg.m CheckFunc.m CheckProc.m CheckChan.m CheckBuiltin.m CheckAtom.m CheckOpNode.m CheckSig.m CheckCall.m CheckExpr.m CheckContract.m CheckType.m CheckTypeTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o CheckTypeTest $(addprefix ../,$^)
$(BUILD)/CheckStmtTest: Names.m Types.m TypeRel.m Symbols.m Sem.m Diag.m Scan.m Annot.m Ast.m PState.m ParseExpr.m ParseType.m ParseStmt.m Predef.m CheckCtx.m CheckAccess.m CheckOps.m CheckArg.m CheckFunc.m CheckProc.m CheckChan.m CheckBuiltin.m CheckAtom.m CheckOpNode.m CheckSig.m CheckCall.m CheckExpr.m CheckSimple.m CheckCase.m CheckFor.m CheckTask.m CheckStmt.m CheckStmtTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o CheckStmtTest $(addprefix ../,$^)
$(BUILD)/CheckDeclTest: Names.m Types.m TypeRel.m Symbols.m Sem.m Diag.m Scan.m Annot.m Ast.m PState.m ParseExpr.m ParseType.m ParseStmt.m ParseDecl.m Predef.m CheckCtx.m CheckAccess.m CheckOps.m CheckArg.m CheckFunc.m CheckProc.m CheckChan.m CheckBuiltin.m CheckAtom.m CheckOpNode.m CheckSig.m CheckCall.m CheckExpr.m CheckContract.m CheckType.m CheckSimple.m CheckCase.m CheckFor.m CheckTask.m CheckStmt.m CheckData.m CheckTypeDecl.m CheckProcDecl.m CheckLinear.m CheckBody.m RtSym.m ModKind.m CheckSystem.m CheckService.m CheckDecl.m CheckDeclTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o CheckDeclTest $(addprefix ../,$^)

$(BUILD)/StdLibTest: StdLibTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o StdLibTest $(addprefix ../,$^)
