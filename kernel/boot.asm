; Загрузочная заглушка ядра MOS (docs/KERNEL.md, раздел 5): единственный код на ассемблере.
; Загрузчик Multiboot (QEMU -kernel) передаёт управление в 32-битном режиме без страниц;
; заглушка строит таблицы страниц (первый 1 ГиБ отображён сам на себя страницами по 2 МиБ),
; включает SSE и 64-битный режим, кладёт сведения загрузки в блок загрузки и вызывает
; okc_main -- тела модулей программы, затем okc_join (KTask: ждать, пока кончатся задачи).
; После него -- выход из QEMU с кодом 0 (isa-debug-exit).
;
; Блок загрузки (читают KMem и KTrap) -- сразу за заголовком Multiboot, по адресу 100020h:
; +0 -- адрес сведений Multiboot, +8 -- конец образа ядра с bss и стеком, +16 -- начало
; сторожевой области (по 8 байтов).
;
; Стек (8 МиБ) -- в своём разделе .stack; под ним сторожевая область 2 МиБ (kernel.ld) без
; отображения: переполнение стека даёт отказ страницы, а не порчу памяти (KIdt, KTrap).

MB_MAGIC equ 0x1BADB002
MB_FLAGS equ 0x00010002          ; сведения о памяти; адреса загрузки в заголовке
EXIT     equ 0xF4                ; порт isa-debug-exit

bits 32
section .multiboot
align 4
mb_header:
  dd MB_MAGIC
  dd MB_FLAGS
  dd -(MB_MAGIC + MB_FLAGS)
  dd mb_header                   ; header_addr
  dd mb_header                   ; load_addr: образ начинается с заголовка
  dd _load_end                   ; load_end_addr
  dd _bss_end                    ; bss_end_addr: загрузчик обнуляет bss
  dd _start                      ; entry_addr
boot_block:                      ; 100020h
  dq 0
  dq _bss_end
  dq _guard

section .text
global _start
extern okc_main, okc_join, _load_end, _bss_end, _guard

_start:
  cli
  mov esp, stack_top
  mov [boot_block], ebx
  mov eax, pdpt
  or eax, 3
  mov [pml4], eax
  mov eax, pd
  or eax, 3
  mov [pdpt], eax
  xor ecx, ecx
.page:                           ; pd[i] = i * 2 МиБ, есть, запись, большая страница
  mov eax, ecx
  shl eax, 21
  or eax, 0x83
  mov [pd + ecx * 8], eax
  inc ecx
  cmp ecx, 512
  jne .page
  mov eax, _guard                ; сторожевая область -- без отображения
  shr eax, 21
  mov dword [pd + eax * 8], 0
  mov eax, pml4
  mov cr3, eax
  mov eax, cr4
  or eax, (1 << 5) | (1 << 9) | (1 << 10)    ; PAE, OSFXSR, OSXMMEXCPT
  mov cr4, eax
  mov ecx, 0xC0000080            ; EFER
  rdmsr
  or eax, 1 << 8                 ; LME
  wrmsr
  mov eax, cr0
  and eax, ~(1 << 2)             ; без эмуляции FPU
  or eax, (1 << 31) | (1 << 1) | 1           ; PG, MP, PE
  mov cr0, eax
  lgdt [gdt_ptr]
  jmp 0x08:long_mode

bits 64
long_mode:
  mov ax, 0x10
  mov ds, ax
  mov es, ax
  mov ss, ax
  mov fs, ax
  mov gs, ax
  mov rsp, stack_top
  call okc_main
  call okc_join
  mov dx, EXIT
  xor eax, eax
  out dx, eax
.halt:
  hlt
  jmp .halt

section .rodata
align 8
gdt:
  dq 0
  dq 0x00AF9A000000FFFF          ; код, 64 бита
  dq 0x00CF92000000FFFF          ; данные
gdt_end:
gdt_ptr:
  dw gdt_end - gdt - 1
  dd gdt

section .bss
align 4096
pml4: resb 4096
pdpt: resb 4096
pd:   resb 4096

section .stack nobits alloc write align=16
stack: resb 8388608           ; 8 МиБ, как ulimit -s на Linux: тестам okc нужно > 384 КиБ
stack_top:
