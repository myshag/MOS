#!/bin/sh
# Сквозная проверка того, чего нет в obc (обменная куча, PROCESSES.md): программа xtest/X.m
# собирается okc + clang; вывод должен совпасть с xtest/X.exp, первая строка stderr -- с
# xtest/X.err (если файла нет -- stderr пуст и код возврата 0, иначе код 2).
# Система процессов xtest/sys/S.sys: в каждой строке -- образ и, через пробел, имена, которые
# за ним закреплены (через запятую; +имя -- новая версия сервера имени, D-5). Образ -- модули
# xtest/sys/*.m через запятую, корень -- последний (Store,StoreClient -- клиент сервиса Store;
# v2/Counter -- xtest/sys/v2/Counter.m). Образы запускает пускач okcsys, а вывод, stderr и
# код возврата сверяются с xtest/sys/S.exp и S.err так же. Строка "--" делит систему на
# запуски один за другим (вывод общий, код -- первый ненулевой); между ними живёт только
# состояние сервисов в $OUT/state-S (V-11). Строка "&" отделяет системы, которые работают
# одновременно (разные машины: свои пускачи и обменные кучи; вывод -- по порядку систем).
# Строка net:... -- сетевой прокси пускача (okcnet.c); PORT заменяется номером порта.
# Строка "build модули" только собирает образ; "plan Манифест" собирает манифест
# xtest/deploy/Манифест.m, получает план и запускает систему по нему (okcsys -plan).
# Использование: sh xtest.sh [okc]
OKC=${1:-build/okc}
OUT=build/xtest
mkdir -p $OUT
clang -O2 -w -c rt/okcrt.c -o $OUT/okcrt.o || exit 1
clang -O2 -w -o $OUT/okcsys rt/okcsys.c || exit 1
status=0

# Собрать программу из файлов $1 в $OUT/$2.
build() {
  if ! $OKC build $OUT/$2.ll $1; then echo "$2: okc failed"; return 1; fi
  if ! clang -O2 -w $OUT/$2.ll $OUT/okcrt.o -l:libgc.so.1 -lm -o $OUT/$2; then
    echo "$2: clang failed"; return 1
  fi
}

# Сверить результат $2 (код возврата $3) с ожидаемым $1.exp и $1.err.
verdict() {
  if [ -f $1.err ]; then want=2; err=$(cat $1.err); else want=0; err=""; fi
  if cmp -s $1.exp $OUT/$2.got && [ $3 = $want ] &&
      [ "$(head -1 $OUT/$2.goterr)" = "$err" ]; then
    echo "$2: ok"
  else
    echo "$2: DIFFERENT (exit $3)"; head -3 $OUT/$2.goterr; status=1
  fi
}

for src in xtest/*.m; do
  name=$(basename $src .m)
  build $src $name || { status=1; continue; }
  $OUT/$name > $OUT/$name.got 2> $OUT/$name.goterr < /dev/null
  verdict xtest/$name $name $?
done

# Модули вида system на Linux (docs/KERNEL.md): xtest/low/X.exp -- программа с корнем
# xtest/low/X.m и остальными модулями xtest/low.
for exp in xtest/low/*.exp; do
  name=$(basename $exp .exp)
  build "$(ls xtest/low/*.m | grep -v /$name.m) xtest/low/$name.m" low-$name ||
    { status=1; continue; }
  $OUT/low-$name > $OUT/$name.got 2> $OUT/$name.goterr < /dev/null
  verdict xtest/low/$name $name $?
done

# Кучи, задачи и память ядра на Linux (docs/KERNEL.md, разделы 7-12): точный сборщик
# kernel/KGc.m, обменная куча kernel/KXMem.m и kernel/KXHeap.m, задачи kernel/KTask.m, каналы
# kernel/KChan.m, сервисы kernel/KSvc.m, страницы kernel/KFrame.m и адресные пространства
# kernel/KVm.m с памятью-массивом xtest/gc/KMem.m, процессами xtest/gc/KProc.m (один процесс
# ОС, проверка может действовать от имени разных процессов) и перехватом ловушек
# xtest/gc/KTrap.m. xtest/gc/X.exp -- программа с корнем xtest/gc/X.m; xtest/LinearX.m и
# xtest/ChanX.m -- те же ожидаемые вывод и ошибки, что с рантаймом C.
KHEAP="../kernel/KGc.m xtest/gc/KMem.m xtest/gc/KProc.m xtest/gc/KTrap.m ../kernel/KIdle.m
  ../kernel/KXMem.m ../kernel/KXHeap.m ../kernel/KTask.m ../kernel/KChan.m ../kernel/KSvc.m
  ../kernel/KFrame.m ../kernel/KVm.m"
for exp in xtest/gc/*.exp; do
  name=$(basename $exp .exp)
  build "$KHEAP xtest/gc/$name.m" gc-$name || { status=1; continue; }
  $OUT/gc-$name > $OUT/$name.got 2> $OUT/$name.goterr < /dev/null
  verdict xtest/gc/$name $name $?
done
for src in xtest/Linear*.m xtest/Chan*.m; do
  name=$(basename $src .m)
  build "$KHEAP $src" k-$name || { status=1; continue; }
  $OUT/k-$name > $OUT/k-$name.got 2> $OUT/k-$name.goterr < /dev/null
  verdict xtest/$name k-$name $?
done

# Манифест xtest/deploy/M.m с ожидаемым планом M.exp: программа печатает план (раздел 8).
for exp in xtest/deploy/*.exp; do
  name=$(basename $exp .exp)
  build "std/Strings.m std/Deploy.m xtest/deploy/$name.m" deploy-$name || { status=1; continue; }
  $OUT/deploy-$name > $OUT/$name.got 2> $OUT/$name.goterr < /dev/null
  verdict xtest/deploy/$name $name $?
done

# Запустить пускачом образы $args в фоне -- часть $part системы (своя обменная куча).
start() {
  OKC_STATE_DIR=$OUT/state-$name timeout 20 $OUT/okcsys $plan $args \
    > $OUT/$name.p$part.got 2> $OUT/$name.p$part.err < /dev/null &
  pids="$pids $!"; part=$((part + 1)); args=""; plan=""
}

# Дождаться частей, дописать их вывод по порядку к $name.got; code -- первый ненулевой код.
run() {
  start
  for pid in $pids; do wait $pid; r=$?; [ $code = 0 ] && code=$r; done
  k=0
  while [ $k -lt $part ]; do
    cat $OUT/$name.p$k.got >> $OUT/$name.got; cat $OUT/$name.p$k.err >> $OUT/$name.goterr
    k=$((k + 1))
  done
  pids=""; part=0
}

n=0
for sys in xtest/sys/*.sys; do
  name=$(basename $sys .sys)
  args=""; plan=""; ok=1; code=0; pids=""; part=0; n=$((n + 1)); port=$((20000 + ($$ * 7 + n) % 30000))
  rm -rf $OUT/state-$name; mkdir -p $OUT/state-$name
  : > $OUT/$name.got; : > $OUT/$name.goterr
  while read mods names; do
    [ -z "$mods" ] && continue
    if [ "$mods" = "--" ]; then run; continue; fi
    if [ "$mods" = "&" ]; then start; continue; fi
    if [ "$mods" = "build" ] || [ "$mods" = "plan" ]; then
      files=""; image=""
      for m in $(echo $names | tr ',' ' '); do files="$files xtest/sys/$m.m"; image=$m; done
      [ "$mods" = "plan" ] && files="std/Strings.m std/Deploy.m xtest/deploy/$names.m"
      build "$files" sys-$image || { ok=0; break; }
      if [ "$mods" = "plan" ]; then
        $OUT/sys-$image > $OUT/$name.plan || { ok=0; break; }
        plan="-plan $OUT/$name.plan $OUT/sys-%n"
      fi
      continue
    fi
    mods=$(echo $mods | sed "s/PORT/$port/"); image=""
    case $mods in
      net:*) arg=$mods ;;
      *)
        files=""
        for m in $(echo $mods | tr ',' ' '); do files="$files xtest/sys/$m.m"; image=$(echo $m | tr / -); done
        build "$files" sys-$image || { ok=0; break; }
        arg=$OUT/sys-$image ;;
    esac
    if [ -n "$names" ]; then args="$args $arg=$names"; else args="$args $arg"; fi
  done < $sys
  [ $ok = 1 ] || { status=1; continue; }
  run
  verdict xtest/sys/$name $name $code
done
exit $status
