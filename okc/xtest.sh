#!/bin/sh
# Сквозная проверка того, чего нет в obc (обменная куча, PROCESSES.md): программа xtest/X.m
# собирается okc + clang; вывод должен совпасть с xtest/X.exp, первая строка stderr -- с
# xtest/X.err (если файла нет -- stderr пуст и код возврата 0, иначе код 2).
# Использование: sh xtest.sh [okc]
OKC=${1:-build/okc}
OUT=build/xtest
mkdir -p $OUT
clang -O2 -w -c rt/okcrt.c -o $OUT/okcrt.o || exit 1
status=0
for src in xtest/*.m; do
  name=$(basename $src .m)
  if ! $OKC build $OUT/$name.ll $src; then echo "$name: okc failed"; status=1; continue; fi
  if ! clang -O2 -w $OUT/$name.ll $OUT/okcrt.o -l:libgc.so.1 -lm -o $OUT/$name; then
    echo "$name: clang failed"; status=1; continue
  fi
  $OUT/$name > $OUT/$name.got 2> $OUT/$name.goterr < /dev/null; e=$?
  if [ -f xtest/$name.err ]; then want=2; err=$(cat xtest/$name.err); else want=0; err=""; fi
  if cmp -s xtest/$name.exp $OUT/$name.got && [ $e = $want ] &&
      [ "$(head -1 $OUT/$name.goterr)" = "$err" ]; then
    echo "$name: ok"
  else
    echo "$name: DIFFERENT (exit $e)"; head -3 $OUT/$name.goterr; status=1
  fi
done
exit $status
