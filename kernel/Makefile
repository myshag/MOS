# Ядро MOS (docs/KERNEL.md): сборка образов и проверка в QEMU.
OKC = ../okc/build/okc

# Образы test/*.m и модульных тестов okc; без QEMU -- только сборка.
test: $(OKC)
	OKC=$(OKC) sh ktest.sh

$(OKC):
	$(MAKE) -C ../okc build/okc

clean:
	rm -rf build

.PHONY: test clean
