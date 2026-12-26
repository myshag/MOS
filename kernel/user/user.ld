/* Раскладка образа процесса MOS (docs/KERNEL.md, раздел 11): с адреса 1 ГиБ (KVm.Low), первым
   -- заголовок для ядра (KUser): "MOS1", вход okc_start, конец данных файла, конец bss,
   okc_main. Плоский образ -- llvm-objcopy -O binary; bss ядро обнуляет само. */
ENTRY(okc_start)
SECTIONS
{
  . = 0x40000000;
  .head : { QUAD(0x31534F4D) QUAD(okc_start) QUAD(_load_end) QUAD(_bss_end) QUAD(okc_main) }
  .text : ALIGN(16) { *(.text .text.*) }
  .rodata : ALIGN(16) { *(.rodata .rodata.*) }
  .data : ALIGN(16) { *(.data .data.*) }
  _load_end = .;
  .bss : ALIGN(16) { *(.bss .bss.*) *(COMMON) }
  _bss_end = .;
  /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) }
}
