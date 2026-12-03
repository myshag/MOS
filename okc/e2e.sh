#!/bin/sh
# Сквозная проверка генератора: каждая тестовая программа из Makefile собирается obc и
# okc + clang; должны совпасть вывод, код возврата и первая строка сообщения об ошибке.
# Использование: sh e2e.sh [okc [std]]   (по умолчанию build/okc; std -- модули, которые okc
# добавляет к каждой программе вместо стандартных модулей рантайма)
OKC=${1:-build/okc}
STD=$2
OUT=build/e2e
mkdir -p $OUT/obc
clang -O2 -w -c rt/okcrt.c -o $OUT/okcrt.o || exit 1
sed -n 's/^\$(BUILD)\/\([A-Za-z]*Test\): \(.*\) | \$(BUILD)$/\1 \2/p' Makefile > $OUT/rules
status=0
while read name deps; do
  srcs=""
  for f in $deps; do srcs="$srcs ../../../$f"; done
  if ! (cd $OUT/obc && obc -rsb -j0 -o $name $srcs); then
    echo "$name: obc failed"; status=1; continue
  fi
  if ! $OKC build $OUT/$name.ll $deps $STD; then echo "$name: okc failed"; status=1; continue; fi
  if ! clang -O2 -w $OUT/$name.ll $OUT/okcrt.o -l:libgc.so.1 -lm -o $OUT/$name; then
    echo "$name: clang failed"; status=1; continue
  fi
  $OUT/obc/$name > $OUT/$name.exp 2> $OUT/$name.experr < /dev/null; e1=$?
  $OUT/$name > $OUT/$name.got 2> $OUT/$name.goterr < /dev/null; e2=$?
  if cmp -s $OUT/$name.exp $OUT/$name.got && [ $e1 = $e2 ] &&
      [ "$(head -1 $OUT/$name.experr)" = "$(head -1 $OUT/$name.goterr)" ]; then
    echo "$name: same"
  else
    echo "$name: DIFFERENT (exit $e1 / $e2)"; status=1
  fi
done < $OUT/rules
exit $status
