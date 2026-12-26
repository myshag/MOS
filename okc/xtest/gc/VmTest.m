(*@ module: VmTest
    kind: main
    purpose: Адресные пространства ядра kernel/KVm.m и страницы kernel/KFrame.m на Linux:
      страницы -- из массива xtest/gc/KMem.m; отображение, поиск адреса, разные каталоги и
      таблицы, два пространства, освобождение возвращает все страницы.
*)
module VmTest;

import KFrame, KVm, Out;

var
  pages: array 64 of longint;   (* адреса страниц, которые дал Map *)

(*@ purpose: Отобразить в пространстве sp страницы va, va + step, ... (n штук), запомнить
      их адреса; результат -- выдано страниц после этого.
    pre 20: (sp > 0) & (n >= 0) & (n <= len(pages))
    modifies: pages, память страниц
    example: Fill(sp, KVm.Low, 1000H, 3)
*)
procedure Fill(sp, va, step: longint; n: integer): longint;
  var result: longint; i: integer;
begin
  assert((sp > 0) & (n >= 0) & (n <= len(pages)), 20);
  for i := 0 to n - 1 do pages[i] := KVm.Map(sp, va + i * step, i mod 2 = 0) end;
  result := KFrame.Used();
  return result
end Fill;

(*@ purpose: Сколько из n страниц, отображённых Fill, Lookup находит по тем же адресам (со
      смещением 8 внутри страницы).
    pre 20: (sp > 0) & (n >= 0) & (n <= len(pages))
    modifies: -
    example: Sum(sp, KVm.Low, 1000H, 3) = 3
*)
procedure Sum(sp, va, step: longint; n: integer): longint;
  var result: longint; i: integer;
begin
  assert((sp > 0) & (n >= 0) & (n <= len(pages)), 20);
  result := 0;
  for i := 0 to n - 1 do
    if KVm.Lookup(sp, va + i * step + 8) = pages[i] + 8 then inc(result) end
  end;
  return result
end Sum;

(*@ purpose: Проверка: одно пространство с соседними страницами и с разбросанными (свой
      каталог и таблицы), второе пространство, освобождение.
    modifies: память страниц, io
    example: Main
*)
procedure Main;
  var a, b: longint;
begin
  a := KVm.New(0); b := KVm.New(0);
  Out.String("new "); Out.Int(short(KFrame.Used()), 0); Out.Ln;
  Out.String("near "); Out.Int(short(Fill(a, KVm.Low, 1000H, 10)), 0);
  Out.Char(" "); Out.Int(short(Sum(a, KVm.Low, 1000H, 10)), 0); Out.Ln;
  Out.String("far "); Out.Int(short(Fill(b, KVm.Low + 1000H, 1000000H, 63)), 0);
  Out.Char(" "); Out.Int(short(Sum(b, KVm.Low + 1000H, 1000000H, 63)), 0); Out.Ln;
  Out.String("missing "); Out.Int(short(KVm.Lookup(a, KVm.Low + 20000H)), 0);
  Out.Char(" "); Out.Int(short(KVm.Lookup(b, KVm.Low)), 0);
  Out.Char(" "); Out.Int(short(KVm.Lookup(a, KVm.High - 8)), 0);
  Out.Char(" "); Out.Int(short(KVm.Lookup(a, KVm.Low + 5) - KVm.Lookup(a, KVm.Low)), 0); Out.Ln;
  KVm.Free(a);
  Out.String("free a "); Out.Int(short(KFrame.Used()), 0); Out.Ln;
  KVm.Free(b);
  Out.String("free b "); Out.Int(short(KFrame.Used()), 0); Out.Ln;
  a := KVm.New(0);
  Out.String("again "); Out.Int(short(Fill(a, KVm.High - 1000H, 1000H, 1)), 0); Out.Ln;
  KVm.Free(a);
  Out.String("end "); Out.Int(short(KFrame.Used()), 0); Out.Ln
end Main;

begin
  Main
end VmTest.
