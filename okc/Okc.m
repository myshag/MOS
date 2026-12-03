(*@ module: Okc
    kind: main
    purpose: Командная строка компилятора Оберона-К: команда check проверяет файлы линтером и
      семантически (вместе, как одну программу).
    note: Использование: okc check файл.m ... Для каждой диагностики печатается строка
      файл:строка:столбец: error|warning: текст; сначала ошибки линтера по файлам, затем
      семантические. Код возврата 1, если есть ошибки.
*)
module Okc;

import Args, Diag, Err, Files, Lint, Out, Sema;

const
  MaxFile = 400000;    (* наибольший размер читаемого файла в знаках *)
  NameBuf = 512;

type
  Text = pointer to array of char;

var
  buf: array MaxFile + 1 of char;
  failed: boolean;
  cmd: array 16 of char;
  arg: array NameBuf of char;
  i: integer;
  sema: Sema.Sema;
  count: integer;                                  (* число файлов в sema *)
  names: array Sema.MaxUnits of array NameBuf of char;
  sems: array Sema.MaxUnits of Diag.List;           (* семантические ошибки файлов *)

(*@ purpose: Прочитать файл name в buf; ok = false, если файл не открылся или слишком велик.
    post 60: ~ok or (buf[len(buf) - 1] = 0X)
    modifies: buf, ok
    example: для существующего файла ok = true
*)
procedure ReadFile(name: array of char; var ok: boolean);
  var f: Files.File; n: integer; c: char;
begin
  ok := false; n := 0; f := nil;
  if name # "" then f := Files.Open(name, "r") end;
  if f # nil then
    (*@ invariant -: buf[0..n) -- прочитанные знаки файла
        variant: MaxFile - n
    *)
    while ~Files.Eof(f) & (n < MaxFile) do
      Files.ReadChar(f, c);
      buf[n] := c; inc(n)
    end;
    ok := Files.Eof(f);
    buf[n] := 0X;
    buf[len(buf) - 1] := 0X;
    Files.Close(f)
  end;
  assert(~ok or (buf[len(buf) - 1] = 0X), 60)
end ReadFile;

(*@ purpose: Напечатать диагностики списка d для файла name.
    pre 20: (d # nil) & (name # "")
    modifies: io
    example: ошибка в строке 3 столбце 5 печатается как "f.m:3:5: error: текст"
*)
procedure Report(name: array of char; d: Diag.List);
  var k: integer; text: array Diag.MaxText of char;
begin
  assert((d # nil) & (name # ""), 20);
  for k := 0 to Diag.Count(d) - 1 do
    Diag.GetText(d, k, text);
    Out.String(name); Out.Char(":");
    Out.Int(Diag.Line(d, k), 0); Out.Char(":"); Out.Int(Diag.Col(d, k), 0);
    if Diag.Severity(d, k) = Diag.Error then Out.String(": error: ")
    else Out.String(": warning: ")
    end;
    Out.String(text); Out.Ln
  end;
  if Diag.Total(d) > Diag.Count(d) then
    Out.String(name); Out.String(": ... and "); Out.Int(Diag.Total(d) - Diag.Count(d), 0);
    Out.String(" more"); Out.Ln
  end
end Report;

(*@ purpose: Копия текста из buf точной длины (параметры-значения копируются на стек, поэтому
      передавать весь buf по цепочке вызовов нельзя).
    post 60: (result # nil) & (result[len(result^) - 1] = 0X)
    modifies: -
    example: для buf = "ab" результат -- массив из 3 знаков
*)
procedure Exact(): Text;
  var result: Text; n: integer;
begin
  n := 0;
  (*@ invariant -: buf[0..n) не содержит 0X
      variant: len(buf) - n
  *)
  while buf[n] # 0X do inc(n) end;
  new(result, n + 1);
  copy(buf, result^);
  assert((result # nil) & (result[len(result^) - 1] = 0X), 60);
  return result
end Exact;

(*@ purpose: Проверить один файл линтером (ошибки печатаются, failed поднимается) и добавить
      его в семантическую проверку.
    pre 20: (sema # nil) & (count >= 0) & (count < Sema.MaxUnits)
    modifies: io, failed, sema^, count, names, sems
    example: файл с синтаксической ошибкой даёт одну строку диагностики и failed = true
*)
procedure CheckFile(name: array of char);
  var ok: boolean; d: Diag.List; text: Text;
begin
  assert((sema # nil) & (count >= 0) & (count < Sema.MaxUnits), 20);
  ReadFile(name, ok);
  if ~ok then
    Err.String(name); Err.String(": cannot read file"); Err.Ln;
    failed := true
  else
    d := Diag.New();
    Lint.Source(buf, d);
    Report(name, d);
    if Diag.Errors(d) > 0 then failed := true end;
    if ~Sema.CanAdd(sema) then
      Err.String(name); Err.String(": too many files"); Err.Ln; failed := true
    else
      copy(name, names[count]); sems[count] := Diag.New();
      text := Exact(); Sema.Add(sema, text^, sems[count]); inc(count)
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
    Report(names[k], sems[k]);
    if Diag.Errors(sems[k]) > 0 then failed := true end
  end
end CheckAll;

begin
  failed := false; count := 0; sema := Sema.New();
  if Args.argc < 3 then
    Err.String("usage: okc check file.m ..."); Err.Ln;
    halt(2)
  end;
  Args.GetArg(1, cmd);
  if cmd # "check" then
    Err.String("unknown command: "); Err.String(cmd); Err.Ln;
    halt(2)
  end;
  for i := 2 to Args.argc - 1 do
    Args.GetArg(i, arg);
    CheckFile(arg)
  end;
  CheckAll;
  if failed then halt(1) end
end Okc.
