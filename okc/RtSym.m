(*@ module: RtSym
    kind: lib
    purpose: Функции, от которых снаружи зависит сгенерированный код (docs/IR.md, раздел 7):
      имена и сигнатуры. Модуль вида system может дать такую функцию процедурой с клаузой
      symbol (Y-2, docs/KERNEL.md).
    note: Сигнатура -- строка "р:аа..": р -- результат, а -- параметры; i -- i32 (integer),
      l -- i64 (longint), p -- ptr (в Обероне-К -- адрес longint), v -- нет результата.
*)
module RtSym;

const
  Count* = 24;      (* число функций *)
  NoSym* = -1;      (* нет такой функции *)
  Syscall* = 20;    (* okc_syscall: системный вызов ядра MOS (вход Machine.SysEntry) *)
  NameLen* = 16;    (* наибольшая длина имени и сигнатуры с 0X *)

(*@ purpose: Имя функции номер i.
    pre 20: (i >= 0) & (i < Count) & (len(s) >= NameLen)
    modifies: s
    example: Name(2, s): s = "okc_new"
*)
procedure Name*(i: integer; var s: array of char);
begin
  assert((i >= 0) & (i < Count) & (len(s) >= NameLen), 20);
  case i of
    0: copy("okc_trap", s)
  | 1: copy("okc_halt", s)
  | 2: copy("okc_new", s)
  | 3: copy("okc_xnew", s)
  | 4: copy("okc_dispose", s)
  | 5: copy("memcpy", s)
  | 6: copy("memmove", s)
  | 7: copy("memset", s)
  | 8: copy("okc_gcnew", s)
  | 9: copy("okc_spawn", s)
  | 10: copy("okc_join", s)
  | 11: copy("okc_channel", s)
  | 12: copy("okc_peer", s)
  | 13: copy("okc_close", s)
  | 14: copy("okc_send", s)
  | 15: copy("okc_receive", s)
  | 16: copy("okc_closed", s)
  | 17: copy("okc_select", s)
  | 18: copy("okc_connect", s)
  | 19: copy("okc_accept", s)
  | 20: copy("okc_syscall", s)
  | 21: copy("okc_start", s)
  | 22: copy("okc_svc_call", s)
  else copy("okc_svc_serve", s)
  end
end Name;

(*@ purpose: Сигнатура функции номер i.
    pre 20: (i >= 0) & (i < Count) & (len(s) >= NameLen)
    modifies: s
    example: Sig(2, s): s = "p:l" -- ptr okc_new(i64)
*)
procedure Sig*(i: integer; var s: array of char);
begin
  assert((i >= 0) & (i < Count) & (len(s) >= NameLen), 20);
  case i of
    0: copy("v:iipi", s)
  | 1: copy("v:i", s)
  | 2: copy("p:l", s)
  | 3: copy("p:lp", s)
  | 4: copy("v:p", s)
  | 5, 6: copy("p:ppl", s)
  | 7: copy("p:pil", s)
  | 8: copy("p:lpp", s)
  | 9: copy("v:pp", s)
  | 10: copy("v:", s)
  | 11, 12: copy("p:p", s)
  | 13: copy("v:p", s)
  | 14: copy("v:pippi", s)
  | 15: copy("p:pipi", s)
  | 16: copy("i:ppi", s)
  | 17: copy("i:ipppi", s)
  | 18, 19: copy("p:pplpi", s)
  | 20: copy("l:lllll", s)
  | 21: copy("v:", s)
  | 22: copy("p:pippi", s)
  else copy("v:p", s)
  end
end Sig;

(*@ purpose: Номер функции с именем name; NoSym, если такой нет.
    post 60: (result = NoSym) or (result >= 0) & (result < Count)
    modifies: -
    example: Find("memset") = 7; Find("printf") = NoSym
*)
procedure Find*(name: array of char): integer;
  var result, i: integer; s: array NameLen of char;
begin
  result := NoSym; i := 0;
  (*@ invariant -: среди функций до i нет функции с именем name
      variant: Count - i
  *)
  while (result = NoSym) & (i < Count) do
    Name(i, s);
    if s = name then result := i end;
    inc(i)
  end;
  assert((result = NoSym) or (result >= 0) & (result < Count), 60);
  return result
end Find;

end RtSym.
