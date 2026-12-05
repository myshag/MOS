(*@ module: OkcIo
    kind: io
    purpose: Файлы и вывод компилятора: чтение исходных текстов, печать диагностик, запись IR.
    note: Исходный текст читается в общий буфер модуля и возвращается копией точной длины
      (параметры-значения копируются на стек, поэтому весь буфер по цепочке вызовов не
      передаётся).
*)
module OkcIo;

import Diag, Files, IrBuf, IrProgram, Out, Sema;

const
  MaxFile* = 400000;    (* наибольший размер читаемого файла в знаках *)
  ChunkLen = 4096;

type
  Text* = pointer to array of char;

var
  buf: array MaxFile + 1 of char;

(*@ purpose: Копия текста из buf точной длины.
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

(*@ purpose: Текст файла name; nil, если файл не открылся или слишком велик.
    modifies: buf
    example: Read("M.m") -- текст модуля M
*)
procedure Read*(name: array of char): Text;
  var result: Text; f: Files.File; n: integer; c: char;
begin
  result := nil; n := 0; f := nil;
  if name # "" then f := Files.Open(name, "r") end;
  if f # nil then
    (*@ invariant -: buf[0..n) -- прочитанные знаки файла
        variant: MaxFile - n
    *)
    while ~Files.Eof(f) & (n < MaxFile) do
      Files.ReadChar(f, c);
      buf[n] := c; inc(n)
    end;
    buf[n] := 0X;
    if Files.Eof(f) then result := Exact() end;
    Files.Close(f)
  end;
  return result
end Read;

(*@ purpose: Напечатать диагностики списка d для файла name.
    pre 20: (d # nil) & (name # "")
    modifies: io
    example: ошибка в строке 3 столбце 5 печатается как "f.m:3:5: error: текст"
*)
procedure Report*(name: array of char; d: Diag.List);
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

(*@ purpose: Записать IR программы, проверенной в s, в файл name; ложь, если файл не
      создан.
    pre 20: (s # nil) & (name # "")
    modifies: io, s^
    example: Build(s, "prog.ll") -- файл prog.ll для clang
*)
procedure Build*(s: Sema.Sema; name: array of char): boolean;
  var result: boolean; f: Files.File; prog: IrBuf.Buf; pos, n: integer;
    chunk: array ChunkLen of char;
begin
  assert((s # nil) & (name # ""), 20);
  prog := IrBuf.New();
  IrProgram.Generate(s, prog);
  f := Files.Open(name, "w");
  result := f # nil;
  if result then
    pos := 0;
    (*@ invariant -: текст prog[0..pos) записан
        variant: IrBuf.Length(prog) - pos
    *)
    while pos < IrBuf.Length(prog) do
      n := IrBuf.Chunk(prog, pos, chunk);
      Files.WriteString(f, chunk); pos := pos + n
    end;
    Files.Close(f)
  end;
  return result
end Build;

end OkcIo.
