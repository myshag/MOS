#!/bin/sh
# Проверка ядра MOS в QEMU (docs/KERNEL.md, раздел 5).
# 1. Программы test/X.m, проверки куч и задач okc/xtest/gc/*Test.m, программы обменной кучи
#    и каналов okc/xtest/LinearX.m и ChanX.m: вывод COM1 сверяется с X.exp рядом с программой,
#    первая строка COM2 -- с X.err (если файла нет -- COM2 пуст и код 0, иначе код 2).
#    Если есть test/X.keys, его строки -- клавиши для команды sendkey монитора QEMU: они
#    посылаются, когда в COM1 появился вывод. Если есть test/X.disk, QEMU получает диск
#    virtio-blk в 1 МиБ, в начале которого -- содержимое X.disk; если есть test/X.net --
#    сетевую карту virtio-net в сети user QEMU (шлюз 10.0.2.2).
# 2. Процессы (docs/KERNEL.md, раздел 11): те же программы (кроме тех, что работают с
#    устройствами ядра) и test/proc/X.m собираются образами процессов kernel/user (X.app) и
#    запускаются пускачом Launch (QEMU -initrd); test/proc/X.sys -- несколько процессов (по
#    программе в строке, путь -- от test/proc; слова после пути -- имена, которые пускач
#    закрепляет за процессом). Ожидаемое -- те же X.exp и X.err, код -- из X.code, если он
#    есть. Системы процессов okc/xtest/sys из SYS (строка .sys -- модули образа через
#    запятую, корень -- последний, и имена) -- каналы между процессами и сервисы (разделы 12
#    и 14) с теми же ожидаемыми, что у okcsys на Linux. Строка "--" делит систему на запуски
#    один за другим (вывод общий, код -- первый ненулевой) с общим диском в 1 МиБ -- на нём
#    сервисы хранят состояние (раздел 16). test/drv/X.sys -- системы с драйверами в кольце 3
#    (раздел 18, слово "pci:VVVV:DDDD" -- устройство процесса); диск системы есть и при одном
#    запуске, если есть X.disk (его начало); X.disk2, X.disk3 -- второй и третий диски.
# 3. Модульные тесты okc (имена -- аргументы или все из TESTS в okc/Makefile): тест
#    собирается для Linux (okc + rt/okcrt.c), для ядра и процессом; вывод, первая строка
#    ошибок и код должны совпасть. Тест, который не собирается для ядра (например, нужен
#    Out.Real), -- пропущен.
# Ядро собирается для x86-64-v2 (SSE4.1: floor без libm), QEMU -- с -cpu max.
# Код QEMU с isa-debug-exit: 2 * код + 1; код программы -- (код QEMU - 1) / 2.
# Использование: sh ktest.sh [тест ...]
OKC=${OKC:-../okc/build/okc}
OUT=build
KMODS="KCopy.m Serial.m KExit.m KTrap.m KMem.m KGc.m KXMem.m KProc.m KIdle.m KXHeap.m KTask.m KChan.m
  KCpu.m KIdt.m KPic.m KTimer.m KKbd.m KPci.m KVirtio.m KBlk.m KStore.m KNet.m
  KFrame.m KVm.m KAcpi.m KIommu.m KUser.m KDev.m KCall.m KSys.m Out.m
  Err.m Timer.m"
UMODS="KCopy.m user/Serial.m KTrap.m user/KExit.m user/KMem.m KGc.m KXMem.m user/KProc.m user/KIdle.m
  KXHeap.m KTask.m KChan.m KSvc.m KVirtio.m user/Dev.m user/Virtio1.m Out.m Err.m user/Timer.m user/UStart.m"
CC="clang -O2 -c -w --target=x86_64-unknown-none-elf -march=x86-64-v2 -fno-pic"
STD="../okc/std/Strings.m ../okc/std/Bit.m ../okc/std/Conv.m"
SYS="Echo Graph Flood Crash Cycle Store Users Pre Down Upgrade Persist"
mkdir -p $OUT
status=0

# Собрать образ ядра $OUT/$1.bin с программой из файлов $2 (корень -- последний).
image() {
  $OKC build $OUT/$1.ll $KMODS $2 > $OUT/$1.log 2>&1 || return 1
  { $CC $OUT/$1.ll -o $OUT/$1.o &&
    ld.lld -T kernel.ld -static -nostdlib $OUT/boot.o $OUT/$1.o -o $OUT/$1.elf &&
    llvm-objcopy -O binary $OUT/$1.elf $OUT/$1.bin; } >> $OUT/$1.log 2>&1
}

# Собрать образ процесса $OUT/$1.app с программой из файлов $2 (корень -- последний).
app() {
  $OKC build $OUT/$1.ll $UMODS $2 > $OUT/$1.log 2>&1 || return 1
  { $CC $OUT/$1.ll -o $OUT/$1.o &&
    ld.lld -T user/user.ld -static -nostdlib $OUT/$1.o -o $OUT/$1.elf &&
    llvm-objcopy -O binary $OUT/$1.elf $OUT/$1.app; } >> $OUT/$1.log 2>&1
}

# Клавиши test/$1.keys для монитора QEMU, когда в COM1 появился вывод (не дольше 20 с).
keys() {
  i=0
  while [ ! -s $OUT/$1.got ] && [ $i -lt 200 ]; do sleep 0.1; i=$((i + 1)); done
  while read k; do echo "sendkey $k"; sleep 0.1; done < ${2:-test/$1.keys}
}

# Запустить образ $1 (с модулями -initrd $3, если есть; в строке модуля могут быть пробелы, с
# модулями -- диски из списка $sysdisk, если задан) под именем $2 (по умолчанию $1): вывод -- $2.got (COM1)
# и $2.goterr (COM2), код -- в code. Если задан $iommu -- машина q35 с IOMMU VT-d (intel-iommu, первым
# устройством), диски -- virtio 1.0 за ним (docs/KERNEL.md, раздел 19). С модулями: $sysnet -- сетевая
# карта virtio-net в сети user QEMU (значение -- каталог сервера TFTP или 1), $syskeys -- файл клавиш,
# которые монитор QEMU нажимает, когда процесс что-то вывел в COM1 (раздел 20); $sysfwd -- guestfwd сети
# user (например tcp:10.0.2.100:7-cmd:cat -- эхо-сервер TCP, раздел 21).
boot() {
  label=${2:-$1}
  rm -f $OUT/$label.got $OUT/$label.goterr
  dev=""
  if [ -f test/$1.disk ]; then
    rm -f $OUT/$1.img; truncate -s 1M $OUT/$1.img
    dd if=test/$1.disk of=$OUT/$1.img conv=notrunc status=none
    dev="-drive file=$OUT/$1.img,if=none,id=d0,format=raw -device virtio-blk-pci,drive=d0"
  fi
  [ -f test/$1.net ] && dev="$dev -netdev user,id=n0 -device virtio-net-pci,netdev=n0"
  if [ -n "$3" ] && [ -n "$sysdisk" ]; then
    dev=""; unit=0; modern=""   # не k: им считает запуски цикл систем
    [ -n "$iommu" ] && { dev="-machine q35 -device intel-iommu,intremap=off"; modern=",disable-legacy=on,iommu_platform=on"; }
    for img in $sysdisk; do
      dev="$dev -drive file=$img,if=none,id=d$unit,format=raw -device virtio-blk-pci,drive=d$unit$modern"
      unit=$((unit + 1))
    done
  fi
  if [ -n "$3" ] && [ -n "$sysnet" ]; then
    tftp=""; [ -d "$sysnet" ] && tftp=",tftp=$sysnet"
    [ -n "$sysfwd" ] && tftp="$tftp,guestfwd=$sysfwd"
    dev="$dev -netdev user,id=n0$tftp -device virtio-net-pci,netdev=n0"
  fi
  if [ -n "$3" ] && [ -n "$syskeys" ]; then
    keys $label $syskeys | timeout 120 qemu-system-x86_64 -cpu max -kernel $OUT/$1.bin -initrd "$3" \
      -m 1024 $dev -display none -no-reboot -serial file:$OUT/$label.got \
      -serial file:$OUT/$label.goterr -monitor stdio \
      -device isa-debug-exit,iobase=0xf4,iosize=0x04 > /dev/null 2>&1
  elif [ -n "$3" ]; then
    timeout 120 qemu-system-x86_64 -cpu max -kernel $OUT/$1.bin -initrd "$3" -m 1024 $dev \
      -display none -no-reboot -serial file:$OUT/$label.got -serial file:$OUT/$label.goterr \
      -device isa-debug-exit,iobase=0xf4,iosize=0x04 < /dev/null > /dev/null 2>&1
  elif [ -f test/$1.keys ]; then
    keys $1 | timeout 120 qemu-system-x86_64 -cpu max -kernel $OUT/$1.bin -m 1024 -display none \
      -no-reboot $dev -serial file:$OUT/$1.got -serial file:$OUT/$1.goterr -monitor stdio \
      -device isa-debug-exit,iobase=0xf4,iosize=0x04 > /dev/null 2>&1
  else
    timeout 120 qemu-system-x86_64 -cpu max -kernel $OUT/$1.bin -m 1024 -display none -no-reboot \
      $dev -serial file:$OUT/$1.got -serial file:$OUT/$1.goterr \
      -device isa-debug-exit,iobase=0xf4,iosize=0x04 < /dev/null > /dev/null 2>&1
  fi
  code=$?
  if [ $((code % 2)) = 1 ]; then code=$(((code - 1) / 2)); else code="qemu-$code"; fi
}

# Сверить результат $2 (вывод $2.got и $2.goterr, код -- code) с ожидаемым $1.exp, $1.err и
# $1.code.
check() {
  if [ -f $1.err ]; then want=2; err=$(cat $1.err); else want=0; err=""; fi
  [ -f $1.code ] && want=$(cat $1.code)
  if cmp -s $1.exp $OUT/$2.got && [ "$code" = $want ] &&
      [ "$(head -1 $OUT/$2.goterr)" = "$err" ]; then
    echo "$2: ok"
  else
    echo "$2: DIFFERENT (code $code)"; head -3 $OUT/$2.goterr; status=1
  fi
}

nasm -f elf64 boot.asm -o $OUT/boot.o || exit 1
if ! command -v qemu-system-x86_64 > /dev/null; then
  echo "ktest: qemu-system-x86_64 not found -- images are only built"; noqemu=1
fi

if [ $# = 0 ]; then
  for src in test/*.m ../okc/xtest/gc/*Test.m ../okc/xtest/Linear*.m ../okc/xtest/Chan*.m; do
    name=$(basename $src .m)
    case $name in XProcTest|SvcTest) continue ;; esac   # только Linux (xtest/gc/KProc.m, KTrap.m)
    if ! image $name $src; then echo "$name: build failed"; cat $OUT/$name.log; status=1; continue; fi
    [ -n "$noqemu" ] && { echo "$name: built"; continue; }
    boot $name
    check $(dirname $src)/$name $name
  done
  image Launch Launch.m || { echo "Launch: build failed"; cat $OUT/Launch.log; exit 1; }
  for src in test/Hello.m test/Stack.m test/Tick.m test/Trap.m test/proc/*.m \
      ../okc/xtest/gc/GcTest.m ../okc/xtest/gc/XHeapTest.m ../okc/xtest/gc/TaskTest.m \
      ../okc/xtest/Linear*.m ../okc/xtest/Chan*.m; do
    name=$(basename $src .m)
    if ! app p-$name $src; then echo "p-$name: build failed"; cat $OUT/p-$name.log; status=1; continue; fi
    [ -n "$noqemu" ] && { echo "p-$name: built"; continue; }
    boot Launch p-$name $OUT/p-$name.app
    check $(dirname $src)/$name p-$name
  done
  for sys in test/proc/*.sys test/drv/*.sys $(for s in $SYS; do echo ../okc/xtest/sys/$s.sys; done); do
    name=$(basename $sys .sys); dir=$(dirname $sys); mods=""; i=0; ok=1
    rm -f $OUT/p-$name.parts
    while read prog names; do
      if [ "$prog" = "--" ]; then echo "$mods" >> $OUT/p-$name.parts; mods=""; continue; fi
      i=$((i + 1))
      case $prog in
        *.m) src=$dir/$prog ;;
        *) src=$(echo $prog | tr ',' '\n' | sed "s#.*#$dir/&.m#" | tr '\n' ' ') ;;
      esac
      app p-$name-$i "$src" || { echo "p-$name: build failed ($prog)"; ok=0; break; }
      mods="$mods${mods:+,}$OUT/p-$name-$i.app${names:+ $names}"
    done < $sys
    echo "$mods" >> $OUT/p-$name.parts
    [ $ok = 0 ] && { status=1; continue; }
    [ -n "$noqemu" ] && { echo "p-$name: built"; continue; }
    # Запуски по очереди с общим диском (если их несколько или есть $dir/$name.disk -- начало
    # диска; $name.disk2, $name.disk3 -- ещё диски; $name.iommu -- машина с IOMMU; $name.net --
    # сетевая карта, каталог $name.tftp -- файлы сервера TFTP; $name.fwd -- guestfwd; $name.keys --
    # клавиши); вывод -- общий.
    sysdisk=""; iommu=""; sysnet=""; syskeys=""; sysfwd=""
    [ -f $dir/$name.iommu ] && iommu=1
    [ -f $dir/$name.fwd ] && { sysnet=1; sysfwd=$(head -1 $dir/$name.fwd); }
    [ -f $dir/$name.net ] && sysnet=1
    [ -d $dir/$name.tftp ] && sysnet=$(cd $dir/$name.tftp && pwd)
    [ -f $dir/$name.keys ] && syskeys=$dir/$name.keys
    if [ $(wc -l < $OUT/p-$name.parts) -gt 1 ] || [ -f $dir/$name.disk ]; then
      for part in disk disk2 disk3; do
        [ $part != disk ] && [ ! -f $dir/$name.$part ] && continue
        img=$OUT/p-$name.$part.img; rm -f $img; truncate -s 1M $img
        [ -f $dir/$name.$part ] && dd if=$dir/$name.$part of=$img conv=notrunc status=none
        sysdisk="$sysdisk${sysdisk:+ }$img"
      done
    fi
    : > $OUT/p-$name.all; : > $OUT/p-$name.allerr; first=0; k=0
    while read m; do
      k=$((k + 1)); boot Launch p-$name-run$k "$m" < /dev/null
      cat $OUT/p-$name-run$k.got >> $OUT/p-$name.all
      cat $OUT/p-$name-run$k.goterr >> $OUT/p-$name.allerr
      [ "$first" = 0 ] && first=$code
    done < $OUT/p-$name.parts
    sysdisk=""; iommu=""; sysnet=""; syskeys=""; sysfwd=""; code=$first
    cp $OUT/p-$name.all $OUT/p-$name.got; cp $OUT/p-$name.allerr $OUT/p-$name.goterr
    check $dir/$name p-$name
  done
  set -- $(sed -n 's/^TESTS = //p' ../okc/Makefile)
fi

clang -O2 -w -c ../okc/rt/okcrt.c -o $OUT/okcrt.o || exit 1
for t in "$@"; do
  files=$(sed -n "s#^\$(BUILD)/$t: \(.*\) | \$(BUILD)\$#\1#p" ../okc/Makefile)
  [ -z "$files" ] && { echo "$t: no rule in okc/Makefile"; status=1; continue; }
  files=$(for f in $files; do echo ../okc/$f; done)
  # Linux: эталон.
  if ! $OKC build $OUT/$t.linux.ll $STD $files > /dev/null 2>&1 ||
      ! clang -O2 -w $OUT/$t.linux.ll $OUT/okcrt.o -l:libgc.so.1 -lm -o $OUT/$t.linux; then
    echo "$t: Linux build failed"; status=1; continue
  fi
  $OUT/$t.linux > $OUT/$t.exp 2> $OUT/$t.experr < /dev/null; want=$?
  if ! image $t "$STD $files"; then echo "$t: skipped ($(grep -m1 error $OUT/$t.log))"; continue; fi
  [ -f $OUT/Launch.bin ] || image Launch Launch.m || { echo "Launch: build failed"; exit 1; }
  if ! app p-$t "$STD $files"; then echo "p-$t: build failed"; status=1; continue; fi
  [ -n "$noqemu" ] && { echo "$t: built"; continue; }
  boot $t
  if cmp -s $OUT/$t.exp $OUT/$t.got && [ "$code" = $want ] &&
      [ "$(head -1 $OUT/$t.goterr)" = "$(head -1 $OUT/$t.experr)" ]; then
    echo "$t: same"
  else
    echo "$t: DIFFERENT (code $code, Linux $want)"; head -3 $OUT/$t.goterr; status=1
  fi
  boot Launch p-$t $OUT/p-$t.app
  if cmp -s $OUT/$t.exp $OUT/p-$t.got && [ "$code" = $want ] &&
      [ "$(head -1 $OUT/p-$t.goterr)" = "$(head -1 $OUT/$t.experr)" ]; then
    echo "p-$t: same"
  else
    echo "p-$t: DIFFERENT (code $code, Linux $want)"; head -3 $OUT/p-$t.goterr; status=1
  fi
done
exit $status
