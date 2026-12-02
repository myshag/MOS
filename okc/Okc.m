(*@ module: Okc
    kind: main
    purpose: Командная строка компилятора Оберона-К: команда check проверяет файлы линтером.
    note: Использование: okc check файл.m ... Для каждой диагностики печатается строка
      файл:строка:столбец: error|warning: текст. Код возврата 1, если есть ошибки.
*)
module Okc;

import Args, Ast, Diag, Err, Files, LintContract, Out, ParseDecl, PState;

const
  MaxFile = 400000;    (* наибольший размер читаемого файла в знаках *)
  NameBuf = 512;

var
  buf: array MaxFile + 1 of char;
  failed: boolean;

(*@ purpose: Прочитать файл name в buf; ok = false, если файл не открылся или слишком велик.
    pre 20: name # ""
    post 60: ~ok or (buf[len(buf) - 1] = 0X)
    modifies: buf, ok
    example: для существующего файла ok = true
*)
procedure ReadFile(name: array of char; var ok: boolean);
  var f: Files.File; n: integer; c: char;
begin
  assert(name # "", 20);
  ok := false; n := 0;
  f := Files.Open(name, "r");
  if f # nil then
    Files.ReadChar(f, c);
    (*@ invariant -: buf[0..n) -- прочитанные знаки файла
        variant: MaxFile - n
    *)
    while ~Files.Eof(f) & (n < MaxFile) do
      buf[n] := c; inc(n);
      Files.ReadChar(f, c)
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
  var i: integer; text: array Diag.MaxText of char;
begin
  assert((d # nil) & (name # ""), 20);
  for i := 0 to Diag.Count(d) - 1 do
    Diag.GetText(d, i, text);
    Out.String(name); Out.Char(":");
    Out.Int(Diag.Line(d, i), 0); Out.Char(":"); Out.Int(Diag.Col(d, i), 0);
    if Diag.Severity(d, i) = Diag.Error then Out.String(": error: ") else Out.String(": warning: ") end;
    Out.String(text); Out.Ln
  end;
  if Diag.Total(d) > Diag.Count(d) then
    Out.String(name); Out.String(": ... and "); Out.Int(Diag.Total(d) - Diag.Count(d), 0);
    Out.String(" more"); Out.Ln
  end
end Report;

(*@ purpose: Проверить один файл: разбор и линтер; ошибки печатаются, failed поднимается.
    pre 20: name # ""
    modifies: io, failed
    example: файл с синтаксической ошибкой даёт одну строку диагностики и failed = true
*)
procedure CheckFile(name: array of char);
  var ok: boolean; t: Ast.Tree; d: Diag.List; p: PState.Parser; root: integer;
begin
  assert(name # "", 20);
  ReadFile(name, ok);
  if ~ok then
    Err.String(name); Err.String(": cannot read file"); Err.Ln;
    failed := true
  else
    t := Ast.New(); d := Diag.New();
    p := PState.New(buf, t, d);
    root := ParseDecl.Module(p);
    if ~PState.Failed(p) then LintContract.Check(t, root, d) end;
    Report(name, d);
    if Diag.Errors(d) > 0 then failed := true end
  end
end CheckFile;

var cmd: array 16 of char; arg: array NameBuf of char; i: integer;

begin
  failed := false;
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
  if failed then halt(1) end
end Okc.
