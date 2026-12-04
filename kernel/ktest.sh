#!/bin/sh
# Проверка ядра MOS в QEMU (docs/KERNEL.md, раздел 5).
# 1. Программы test/X.m, проверки куч и задач okc/xtest/gc/*Test.m, программы обменной кучи
#    и каналов okc/xtest/LinearX.m и ChanX.m: вывод COM1 сверяется с X.exp рядом с программой,
#    первая строка COM2 -- с X.err (если файла нет -- COM2 пуст и код 0, иначе код 2).
#    Если есть test/X.keys, его строки -- клавиши для команды sendkey монитора QEMU: они
#    посылаются, когда в COM1 появился вывод. Если есть test/X.disk, QEMU получает диск
#    virtio-blk в 1 МиБ, в начале которого -- содержимое X.disk.
# 2. Модульные тесты okc (имена -- аргументы или все из TESTS в okc/Makefile): тест
#    собирается для Linux (okc + rt/okcrt.c) и для ядра; вывод, первая строка ошибок и код
#    должны совпасть. Тест, который не собирается для ядра (например, нужен Out.Real), --
#    пропущен.
# Ядро собирается для x86-64-v2 (SSE4.1: floor без libm), QEMU -- с -cpu max.
# Код QEMU с isa-debug-exit: 2 * код + 1; код программы -- (код QEMU - 1) / 2.
# Использование: sh ktest.sh [тест ...]
OKC=${OKC:-../okc/build/okc}
OUT=build
KMODS="KCopy.m Serial.m KTrap.m KMem.m KGc.m KXHeap.m KTask.m KChan.m KCpu.m KIdt.m KPic.m KTimer.m KKbd.m KPci.m KVirtio.m KBlk.m Out.m Err.m Timer.m"
STD="../okc/std/Strings.m ../okc/std/Bit.m ../okc/std/Conv.m"
mkdir -p $OUT
status=0

# Собрать образ ядра $OUT/$1.bin с программой из файлов $2 (корень -- последний).
image() {
  $OKC build $OUT/$1.ll $KMODS $2 > $OUT/$1.log 2>&1 || return 1
  { clang -O2 -c -w --target=x86_64-unknown-none-elf -march=x86-64-v2 -fno-pic $OUT/$1.ll \
      -o $OUT/$1.o &&
    ld.lld -T kernel.ld -static -nostdlib $OUT/boot.o $OUT/$1.o -o $OUT/$1.elf &&
    llvm-objcopy -O binary $OUT/$1.elf $OUT/$1.bin; } >> $OUT/$1.log 2>&1
}

# Клавиши test/$1.keys для монитора QEMU, когда в COM1 появился вывод (не дольше 20 с).
keys() {
  i=0
  while [ ! -s $OUT/$1.got ] && [ $i -lt 200 ]; do sleep 0.1; i=$((i + 1)); done
  while read k; do echo "sendkey $k"; sleep 0.1; done < test/$1.keys
}

# Запустить образ $1: вывод -- $1.got (COM1) и $1.goterr (COM2), код -- в code.
boot() {
  rm -f $OUT/$1.got $OUT/$1.goterr
  dev=""
  if [ -f test/$1.disk ]; then
    rm -f $OUT/$1.img; truncate -s 1M $OUT/$1.img
    dd if=test/$1.disk of=$OUT/$1.img conv=notrunc status=none
    dev="-drive file=$OUT/$1.img,if=none,id=d0,format=raw -device virtio-blk-pci,drive=d0"
  fi
  if [ -f test/$1.keys ]; then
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

nasm -f elf64 boot.asm -o $OUT/boot.o || exit 1
if ! command -v qemu-system-x86_64 > /dev/null; then
  echo "ktest: qemu-system-x86_64 not found -- images are only built"; noqemu=1
fi

if [ $# = 0 ]; then
  for src in test/*.m ../okc/xtest/gc/*Test.m ../okc/xtest/Linear*.m ../okc/xtest/Chan*.m; do
    name=$(basename $src .m)
    if ! image $name $src; then echo "$name: build failed"; cat $OUT/$name.log; status=1; continue; fi
    [ -n "$noqemu" ] && { echo "$name: built"; continue; }
    boot $name
    dir=$(dirname $src)
    if [ -f $dir/$name.err ]; then want=2; err=$(cat $dir/$name.err); else want=0; err=""; fi
    if cmp -s $dir/$name.exp $OUT/$name.got && [ "$code" = $want ] &&
        [ "$(head -1 $OUT/$name.goterr)" = "$err" ]; then
      echo "$name: ok"
    else
      echo "$name: DIFFERENT (code $code)"; head -3 $OUT/$name.goterr; status=1
    fi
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
  [ -n "$noqemu" ] && { echo "$t: built"; continue; }
  boot $t
  if cmp -s $OUT/$t.exp $OUT/$t.got && [ "$code" = $want ] &&
      [ "$(head -1 $OUT/$t.goterr)" = "$(head -1 $OUT/$t.experr)" ]; then
    echo "$t: same"
  else
    echo "$t: DIFFERENT (code $code, Linux $want)"; head -3 $OUT/$t.goterr; status=1
  fi
done
exit $status
