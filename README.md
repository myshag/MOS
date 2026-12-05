# MOS

Оберон-К — подмножество Оберона-2 с контрактами модулей для надёжного создания программ
с помощью LLM.

- [`docs/SPEC.md`](docs/SPEC.md) — спецификация: язык, контракты, процесс.
- [`docs/PROCESSES.md`](docs/PROCESSES.md) — процессы, каналы, сервисы, развёртывание.
- [`docs/KERNEL.md`](docs/KERNEL.md) — ядро ОС на Обероне-К без C (шаги 1–4 сделаны и проверены в QEMU: вид `system`, `Machine`, `symbol`; загрузка в QEMU; прерывания, исключения, таймер, клавиатура; точный сборщик мусора `kernel/KGc.m` и обменная куча `kernel/KXHeap.m`; задачи ядра `kernel/KTask.m` с `Machine.Switch`; каналы, `select`, `connect`/`accept` ядра `kernel/KChan.m`).
- [`docs/CPU.md`](docs/CPU.md) — мозговой штурм: процессор под Оберон-К (цена проверок, расширение RISC-V, транспьютер на ПЛИС и в кремнии).
- [`docs/CPU-PLAN.md`](docs/CPU-PLAN.md) — план разработки процессора: своя ISA, эмулятор и бэкенд LLVM, многоядерный процессор с аппаратными каналами на ПЛИС; проверки и вехи.
- [`docs/LLM-CARD.md`](docs/LLM-CARD.md) — краткая памятка для вставки в запрос к модели.
- [`examples/`](examples/) — эталонные модули и тесты.
- [`okc/`](okc/) — компилятор Оберона-К на самом Обероне-К (в работе: `Diag`, `Scan`, `Annot`, `Ast`, `PState`, `AstShow`, `ParseExpr`, `ParseType`, `ParseStmt`, `ParseDecl`, `LintContract`, `LintModule`, `LintNames`, `LintFrame`, `LintSize`, `LintText` с тестами; `LintRules` и `Lint` — фасады линтера; семантика: `Names`, `Types`, `TypeRel`, `Symbols`, `Sem`, `Predef`, `CheckOps`, `CheckCtx`, `CheckAccess`, `CheckAtom`, `CheckOpNode`, `CheckArg`, `CheckFunc`, `CheckProc`, `CheckBuiltin`, `CheckSig`, `CheckCall`, `CheckExpr` (выражения), `CheckType`, `CheckSimple`, `CheckCase`, `CheckFor`, `CheckStmt` (операторы), `CheckData`, `CheckTypeDecl`, `CheckProcDecl`, `CheckBody`, `CheckDecl` (описания и модуль), `StdText` (интерфейсы стандартных модулей), `Unit`, `Sema` (программа из нескольких модулей); `Okc` — программа `okc check <файлы>` (линтер и семантическая проверка), `make lint` проверяет проект).

## Проверка примеров

Нужен компилятор [Oxford Oberon-2](https://github.com/Spivoxity/obc-3) (`obc`).

```
cd examples
make test          # собрать и выполнить тесты
make all           # тесты и программа build/rpn
build/rpn "3 4 + 5 *"
```
