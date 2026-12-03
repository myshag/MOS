/* Раскладка ядра MOS: образ с адреса 1 МиБ, заголовок Multiboot -- первым. */
ENTRY(_start)
SECTIONS
{
  . = 1M;
  .text : { *(.multiboot) *(.text .text.*) }
  .rodata : ALIGN(16) { *(.rodata .rodata.*) }
  .data : ALIGN(16) { *(.data .data.*) }
  _load_end = .;
  .bss : ALIGN(4096) { *(.bss .bss.*) *(COMMON) }
  /* Сторож стека: большая страница, которую boot.asm не отображает; стек -- сразу над ней. */
  . = ALIGN(2M);
  _stack_guard = .;
  . += 2M;
  .stack (NOLOAD) : { *(.stack) }
  _bss_end = ALIGN(4096);
  /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) }
}
