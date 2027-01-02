#!/bin/sh
# Замеры для docs/CPU.md (разделы 2 и 7.1): цена проверок и обмен сообщениями.
# 1. okc компилирует сам себя в вариантах, где из IR убраны вызовы okc_trap нужного вида
#    (блок остаётся с unreachable, и LLVM выбрасывает саму проверку); вывод всех вариантов
#    должен совпасть с IR, который дал okc. Время -- лучшее из BENCH_RUNS прогонов (по
#    умолчанию 12); число инструкций и условных переходов -- valgrind, если он есть и
#    BENCH_VG не 0. Сборки вариантов -- без сборщика мусора (bench/gcstub.c) и с малым
#    резервом обменной кучи: иначе их не принимает valgrind; время меряется на тех же сборках.
# 2. Круг запрос-ответ: две задачи одного процесса (bench/PingTask.m, 1 млн кругов), два
#    процесса через пускач okcsys (bench/PingServer.m и PingClient.m, 100 тыс. кругов) и
#    нижняя граница на C -- два потока с активным ожиданием (bench/spin.c, нужно 2 ядра).
# Использование: sh bench.sh okc "модули okc"   (make bench; около двух минут)
OKC=${1:-build/okc}
SRC=$2
OUT=build/bench
RUNS=${BENCH_RUNS:-12}
VG=${BENCH_VG:-1}
VARIANTS="full noassert noidx nonil nosafety none"
mkdir -p $OUT
[ -n "$SRC" ] || { echo "bench.sh: нет списка модулей okc"; exit 1; }
command -v valgrind > /dev/null || VG=0
status=0

# Виды okc_trap (docs/IR.md, раздел 6), которые убирает вариант $1; пусто -- ничего.
kinds() {
  case $1 in
    noassert) echo '1' ;;
    noidx) echo '2' ;;
    nonil) echo '3' ;;
    nosafety) echo '(2|3|4|5|6|9)' ;;
    none) echo '[0-9]+' ;;
    *) echo '' ;;
  esac
}

# Время в мс: лучшее из $RUNS прогонов команды "$@" (вывод отбрасывается).
best() {
  b=""; k=0
  while [ $k -lt $RUNS ]; do
    s=$(date +%s%N); "$@" > /dev/null 2>&1; e=$(date +%s%N)
    t=$(( (e - s) / 1000000 ))
    if [ -z "$b" ] || [ $t -lt $b ]; then b=$t; fi
    k=$((k + 1))
  done
  echo $b
}

# ---------- 1. цена проверок ----------

$OKC build $OUT/okc.ll $SRC || exit 1
for v in $VARIANTS; do
  k=$(kinds $v)
  # Образец с отступом: в IR есть строковые константы с тем же текстом.
  if [ -z "$k" ]; then cp $OUT/okc.ll $OUT/$v.ll
  else grep -vE "^  call void @okc_trap\(i32 $k," $OUT/okc.ll > $OUT/$v.ll; fi
  clang -O2 -w -DXREGION="(64L<<20)" $OUT/$v.ll rt/okcrt.c bench/gcstub.c -lm \
    -o $OUT/okc-$v &
done
wait
for v in $VARIANTS; do
  [ -x $OUT/okc-$v ] || { echo "$v: clang failed"; exit 1; }
  $OUT/okc-$v build $OUT/$v.out.ll $SRC
  if ! cmp -s $OUT/okc.ll $OUT/$v.out.ll; then echo "$v: вывод отличается"; status=1; fi
done
if [ $VG != 0 ]; then
  for v in $VARIANTS; do
    valgrind --tool=callgrind --branch-sim=yes --callgrind-out-file=/dev/null \
      $OUT/okc-$v build $OUT/vg-$v.ll $SRC > /dev/null 2> $OUT/vg-$v.txt &
  done
  wait
fi

echo "Цена проверок: okc компилирует сам себя"
echo "функций в IR: $(grep -c '^define' $OUT/okc.ll); места ловушек по видам:"
grep -oE '^  call void @okc_trap\(i32 [0-9]+' $OUT/okc.ll | sed 's/.*(i32 //' | sort -n |
  uniq -c | awk '
    BEGIN { n[1] = "assert"; n[2] = "index"; n[3] = "nil"; n[4] = "div"; n[5] = "case"
            n[6] = "copy"; n[9] = "return" }
    { printf "  %-8s %6d\n", ($2 in n ? n[$2] : "kind " $2), $1; s += $1 }
    END { printf "  %-8s %6d\n", "total", s }'
printf "%-10s %16s %8s %16s %10s %8s\n" variant instructions % branches ms %
for v in $VARIANTS; do
  t=$(best $OUT/okc-$v build $OUT/t.ll $SRC)
  ir="-"; bc="-"
  if [ $VG != 0 ]; then
    ir=$(sed -n 's/.*Collected : \([0-9]*\) \([0-9]*\).*/\1/p' $OUT/vg-$v.txt)
    bc=$(sed -n 's/.*Collected : \([0-9]*\) \([0-9]*\).*/\2/p' $OUT/vg-$v.txt)
  fi
  [ $v = full ] && { ir0=$ir; t0=$t; }
  echo "$v $ir $bc $t $ir0 $t0" | awk '{
    pi = ($2 == "-" ? "-" : sprintf("%.1f", 100 * $2 / $5))
    printf "%-10s %16s %8s %16s %10d %8.1f\n", $1, $2, pi, $3, $4, 100 * $4 / $6 }'
done
[ $VG = 0 ] && echo "(valgrind нет или BENCH_VG=0: числа инструкций не считались)"

# ---------- 2. обмен сообщениями ----------

clang -O2 -w -c rt/okcrt.c -o $OUT/okcrt.o || exit 1
clang -O2 -w -o $OUT/okcsys rt/okcsys.c || exit 1
for p in PingTask PingServer PingClient; do
  $OKC build $OUT/$p.ll bench/$p.m &&
    clang -O2 -w $OUT/$p.ll $OUT/okcrt.o -l:libgc.so.1 -lm -o $OUT/$p || exit 1
done
[ "$($OUT/PingTask)" = 500000 ] || { echo "PingTask: неверный ответ"; status=1; }
[ "$($OUT/okcsys $OUT/PingServer=/svc/ping $OUT/PingClient)" = 150000 ] ||
  { echo "PingServer/PingClient: неверный ответ"; status=1; }
RUNS=3
task=$(best $OUT/PingTask)
procs=$(best $OUT/okcsys $OUT/PingServer=/svc/ping $OUT/PingClient)
echo
echo "Обмен сообщениями: круг запрос-ответ"
echo "$task $procs" | awk '{
  printf "  задачи одного процесса     %8.2f мкс\n", $1 * 1000 / 1000000
  printf "  процессы через okcsys      %8.2f мкс\n", $2 * 1000 / 100000 }'
if [ "$(nproc)" -ge 2 ]; then
  clang -O2 -pthread bench/spin.c -o $OUT/spin || exit 1
  ns=$($OUT/spin); k=1
  while [ $k -lt 3 ]; do n=$($OUT/spin); [ $n -lt $ns ] && ns=$n; k=$((k + 1)); done
  echo "$ns" | awk '{ printf "  C, активное ожидание       %8.2f мкс\n", $1 / 1000 }'
else
  echo "  C, активное ожидание       нужно 2 ядра"
fi
exit $status
