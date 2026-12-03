(*@ module: Okc
    kind: main
    purpose: Командная строка компилятора Оберона-К: проверка файлов программы и генерация IR.
    note: Использование: okc check файл.m ... -- линтер и семантическая проверка всех файлов
      вместе, как одной программы; okc build выход.ll файл.m ... -- то же и, если ошибок нет,
      текст LLVM IR программы в файл выход.ll. Для каждой диагностики печатается строка
      файл:строка:столбец: error|warning: текст; сначала ошибки линтера по файлам, затем
      семантические. Код возврата 1, если есть ошибки, 2 -- при неверной командной строке.
*)
module Okc;

import Args, Diag, Err, Lint, OkcIo, Sema;

const
  NameBuf = 512;

var
  failed: boolean;
  cmd: array 16 of char;
  arg, output: array NameBuf of char;
  i, first: integer;
  sema: Sema.Sema;
  count: integer;                                  (* число файлов в sema *)
  names: array Sema.MaxUnits of array NameBuf of char;
  sems: array Sema.MaxUnits of Diag.List;           (* семантические ошибки файлов *)

(*@ purpose: Проверить один файл линтером (ошибки печатаются, failed поднимается) и добавить
      его в семантическую проверку.
    pre 20: (sema # nil) & (count >= 0) & (count < Sema.MaxUnits)
    modifies: io, failed, sema^, count, names, sems
    example: файл с синтаксической ошибкой даёт одну строку диагностики и failed = true
*)
procedure CheckFile(name: array of char);
  var d: Diag.List; text: OkcIo.Text;
begin
  assert((sema # nil) & (count >= 0) & (count < Sema.MaxUnits), 20);
  text := OkcIo.Read(name);
  if text = nil then
    Err.String(name); Err.String(": cannot read file"); Err.Ln;
    failed := true
  else
    d := Diag.New();
    Lint.Source(text^, d);
    OkcIo.Report(name, d);
    if Diag.Errors(d) > 0 then failed := true end;
    if ~Sema.CanAdd(sema) then
      Err.String(name); Err.String(": too many files"); Err.Ln; failed := true
    else
      copy(name, names[count]); sems[count] := Diag.New();
      Sema.Add(sema, text^, sems[count]); inc(count)
    end
  end
end CheckFile;

(*@ purpose: Семантически проверить добавленные файлы и напечатать ошибки.
    pre 20: sema # nil
    modifies: io, failed, sema^
    example: присваивание переменной другого модуля даёт ошибку "variable expected"
*)
procedure CheckAll;
  var k: integer;
begin
  assert(sema # nil, 20);
  Sema.Run(sema);
  if Sema.StdErrors(sema) > 0 then
    Err.String("okc: internal error in standard module interfaces"); Err.Ln; failed := true
  end;
  for k := 0 to count - 1 do
    OkcIo.Report(names[k], sems[k]);
    if Diag.Errors(sems[k]) > 0 then failed := true end
  end
end CheckAll;

(*@ purpose: Сообщить о неверной командной строке и завершить программу с кодом 2.
    modifies: io
    example: okc без аргументов
*)
procedure Usage;
begin
  Err.String("usage: okc check file.m ... | okc build out.ll file.m ..."); Err.Ln;
  halt(2)
end Usage;

begin
  failed := false; count := 0; sema := Sema.New(); output := "";
  if Args.argc < 3 then Usage end;
  Args.GetArg(1, cmd);
  first := 2;
  if cmd = "build" then Args.GetArg(2, output); first := 3
  elsif cmd # "check" then Usage
  end;
  if (first >= Args.argc) or (output = "") & (cmd = "build") then Usage end;
  for i := first to Args.argc - 1 do
    Args.GetArg(i, arg);
    CheckFile(arg)
  end;
  CheckAll;
  if ~failed & (cmd = "build") & ~OkcIo.Build(sema, output) then
    Err.String(output); Err.String(": cannot write file"); Err.Ln; failed := true
  end;
  if failed then halt(1) end
end Okc.
