(*@ module: StdText
    kind: lib
    purpose: Тексты интерфейсов стандартных модулей obc на Обероне-К: экспортируемые константы,
      типы, переменные и процедуры с пустыми телами -- для проверки импорта; и встроенного
      модуля Machine (docs/KERNEL.md).
    note: Сигнатуры взяты из исходников библиотеки obc; параметры CONST записаны как параметры-
      значения. Files.Read и Files.Write (SYSTEM.BYTE) и модуль XYplane не описаны.
      Экспортируемые переменные (Args.argc, In.Done, Files.stdin ...) доступны только для чтения:
      присваивание через имя модуля запрещает проверка. Модули не импортируют друг друга.
*)
module StdText;

import Strings;

const
  Count* = 13;      (* число стандартных модулей *)
  MaxText* = 4096;  (* наибольшая длина текста интерфейса с завершающим 0X *)

(*@ purpose: Дописать к buf строку text и пробел.
    pre 20: Strings.Length(buf) + Strings.Length(text) + 1 < len(buf)
    modifies: buf
    example: Add("end M.", buf)
*)
procedure Add(text: array of char; var buf: array of char);
begin
  assert(Strings.Length(buf) + Strings.Length(text) + 1 < len(buf), 20);
  Strings.Append(text, buf); Strings.Append(" ", buf)
end Add;

(*@ purpose: Интерфейсы Out и Err (вывод в стандартные потоки).
    pre 20: len(buf) >= MaxText
    modifies: buf
    example: Streams(true, buf) даёт текст модуля Out
*)
procedure Streams(isOut: boolean; var buf: array of char);
begin
  assert(len(buf) >= MaxText, 20);
  if isOut then
    copy("module Out;", buf);
    Add("procedure LongInt*(n: longint; w: integer); begin end LongInt;", buf)
  else copy("module Err;", buf)
  end;
  Add("procedure Int*(n, w: integer); begin end Int;", buf);
  Add("procedure Real*(x: real; w: integer); begin end Real;", buf);
  Add("procedure LongReal*(x: longreal; w: integer); begin end LongReal;", buf);
  Add("procedure Fixed*(x: longreal; width, dec: integer); begin end Fixed;", buf);
  Add("procedure Char*(c: char); begin end Char;", buf);
  Add("procedure String*(s: array of char); begin end String;", buf);
  Add("procedure Ln*; begin end Ln;", buf);
  if isOut then Add("end Out.", buf) else Add("end Err.", buf) end
end Streams;

(*@ purpose: Интерфейс In (ввод из стандартного потока).
    pre 20: len(buf) >= MaxText
    modifies: buf
    example: In(buf) даёт текст модуля In
*)
procedure In(var buf: array of char);
begin
  assert(len(buf) >= MaxText, 20);
  copy("module In; var Done*: boolean;", buf);
  Add("procedure Open*; begin end Open;", buf);
  Add("procedure Char*(var c: char); begin end Char;", buf);
  Add("procedure Int*(var n: integer); begin end Int;", buf);
  Add("procedure LongInt*(var n: longint); begin end LongInt;", buf);
  Add("procedure Real*(var x: real); begin end Real;", buf);
  Add("procedure LongReal*(var x: longreal); begin end LongReal;", buf);
  Add("procedure Line*(var s: array of char); begin end Line;", buf);
  Add("end In.", buf)
end In;

(*@ purpose: Интерфейс Strings.
    pre 20: len(buf) >= MaxText
    modifies: buf
    example: Str(buf) даёт текст модуля Strings
*)
procedure Str(var buf: array of char);
begin
  assert(len(buf) >= MaxText, 20);
  copy("module Strings;", buf);
  Add("procedure Length*(s: array of char): integer; begin return 0 end Length;", buf);
  Add("procedure Insert*(src: array of char; pos: integer; var dst: array of char);", buf);
  Add("begin end Insert;", buf);
  Add("procedure Append*(src: array of char; var dst: array of char); begin end Append;", buf);
  Add("procedure Delete*(var src: array of char; pos, n: integer); begin end Delete;", buf);
  Add("procedure Replace*(src: array of char; pos: integer; var dst: array of char);", buf);
  Add("begin end Replace;", buf);
  Add("procedure Extract*(src: array of char; pos, n: integer; var dst: array of char);", buf);
  Add("begin end Extract;", buf);
  Add("procedure Pos*(pat, text: array of char; pos: integer): integer;", buf);
  Add("begin return 0 end Pos;", buf);
  Add("procedure Cap*(var src: array of char); begin end Cap;", buf);
  Add("procedure Compare*(s, t: array of char): integer; begin return 0 end Compare;", buf);
  Add("end Strings.", buf)
end Str;

(*@ purpose: Интерфейс Files (без Read и Write).
    pre 20: len(buf) >= MaxText
    modifies: buf
    example: Files(buf) даёт текст модуля Files
*)
procedure Files(var buf: array of char);
begin
  assert(len(buf) >= MaxText, 20);
  copy("module Files; const SeekSet* = 0; SeekCur* = 1; SeekEnd* = 2;", buf);
  Add("type File* = pointer to FileDesc; FileDesc = record end;", buf);
  Add("var stdin*, stdout*, stderr*: File;", buf);
  Add("procedure Open*(name, mode: array of char): File; begin return nil end Open;", buf);
  Add("procedure FDOpen*(fd: integer; mode: array of char): File;", buf);
  Add("begin return nil end FDOpen;", buf);
  Add("procedure Close*(f: File); begin end Close;", buf);
  Add("procedure Eof*(f: File): boolean; begin return true end Eof;", buf);
  Add("procedure Flush*(f: File); begin end Flush;", buf);
  Add("procedure ReadChar*(f: File; var c: char); begin end ReadChar;", buf);
  Add("procedure WriteInt*(f: File; n, width: integer); begin end WriteInt;", buf);
  Add("procedure WriteLongInt*(f: File; n: longint; width: integer); begin end WriteLongInt;", buf);
  Add("procedure WriteReal*(f: File; x: real; w: integer); begin end WriteReal;", buf);
  Add("procedure WriteLongReal*(f: File; x: longreal; w: integer); begin end WriteLongReal;",
    buf);
  Add("procedure WriteFixed*(f: File; x: longreal; width, dec: integer);", buf);
  Add("begin end WriteFixed;", buf);
  Add("procedure WriteChar*(f: File; c: char); begin end WriteChar;", buf);
  Add("procedure WriteString*(f: File; s: array of char); begin end WriteString;", buf);
  Add("procedure WriteLn*(f: File); begin end WriteLn;", buf);
  Add("procedure Seek*(f: File; offset, whence: integer); begin end Seek;", buf);
  Add("procedure Tell*(f: File): integer; begin return 0 end Tell;", buf);
  Add("end Files.", buf)
end Files;

(*@ purpose: Интерфейсы Math (isLong = false, тип real) и MathL (longreal).
    pre 20: len(buf) >= MaxText
    modifies: buf
    example: Math(false, buf) даёт текст модуля Math
*)
procedure Math(isLong: boolean; var buf: array of char);
begin
  assert(len(buf) >= MaxText, 20);
  if isLong then
    copy("module MathL; const pi* = 3.1415926535897932385D0; e* = 2.7182818284590452354D0;", buf);
    Add("procedure Sqrt*(x: longreal): longreal; begin return x end Sqrt;", buf);
    Add("procedure Sin*(x: longreal): longreal; begin return x end Sin;", buf);
    Add("procedure Cos*(x: longreal): longreal; begin return x end Cos;", buf);
    Add("procedure Tan*(x: longreal): longreal; begin return x end Tan;", buf);
    Add("procedure Arctan*(x: longreal): longreal; begin return x end Arctan;", buf);
    Add("procedure Arctan2*(y, x: longreal): longreal; begin return x end Arctan2;", buf);
    Add("procedure Exp*(x: longreal): longreal; begin return x end Exp;", buf);
    Add("procedure Ln*(x: longreal): longreal; begin return x end Ln;", buf);
    Add("procedure Power*(x, y: longreal): longreal; begin return x end Power;", buf);
    Add("end MathL.", buf)
  else
    copy("module Math; const pi* = 3.1415926535897932385; e* = 2.7182818284590452354;", buf);
    Add("procedure Sqrt*(x: real): real; begin return x end Sqrt;", buf);
    Add("procedure Sin*(x: real): real; begin return x end Sin;", buf);
    Add("procedure Cos*(x: real): real; begin return x end Cos;", buf);
    Add("procedure Tan*(x: real): real; begin return x end Tan;", buf);
    Add("procedure Arctan*(x: real): real; begin return x end Arctan;", buf);
    Add("procedure Arctan2*(y, x: real): real; begin return x end Arctan2;", buf);
    Add("procedure Exp*(x: real): real; begin return x end Exp;", buf);
    Add("procedure Ln*(x: real): real; begin return x end Ln;", buf);
    Add("procedure Power*(x, y: real): real; begin return x end Power;", buf);
    Add("end Math.", buf)
  end
end Math;

(*@ purpose: Интерфейсы небольших модулей: Conv, Bit, Args, Random, Timer (номер k = 0 .. 4).
    pre 20: len(buf) >= MaxText
    pre 21: (k >= 0) & (k <= 4)
    modifies: buf
    example: Small(4, buf) даёт текст модуля Timer
*)
procedure Small(k: integer; var buf: array of char);
begin
  assert(len(buf) >= MaxText, 20);
  assert((k >= 0) & (k <= 4), 21);
  if k = 0 then
    copy("module Conv;", buf);
    Add("procedure IntVal*(s: array of char): integer; begin return 0 end IntVal;", buf);
    Add("procedure LongIntVal*(s: array of char): longint; begin return 0 end LongIntVal;", buf);
    Add("procedure RealVal*(s: array of char): real; begin return 0.0 end RealVal;", buf);
    Add("procedure LongRealVal*(s: array of char): longreal;", buf);
    Add("begin return 0.0D0 end LongRealVal;", buf);
    Add("procedure ConvInt*(n: integer; var s: array of char); begin end ConvInt;", buf);
    Add("end Conv.", buf)
  elsif k = 1 then
    copy("module Bit;", buf);
    Add("procedure And*(x, y: integer): integer; begin return x end And;", buf);
    Add("procedure Or*(x, y: integer): integer; begin return x end Or;", buf);
    Add("procedure Xor*(x, y: integer): integer; begin return x end Xor;", buf);
    Add("procedure Not*(x: integer): integer; begin return x end Not;", buf);
    Add("end Bit.", buf)
  elsif k = 2 then
    copy("module Args; var argc*: integer;", buf);
    Add("procedure GetArg*(n: integer; var s: array of char); begin end GetArg;", buf);
    Add("procedure GetEnv*(name: array of char; var s: array of char); begin end GetEnv;", buf);
    Add("end Args.", buf)
  elsif k = 3 then
    copy("module Random; const MAXRAND* = 2147483646;", buf);
    Add("procedure Random*(): integer; begin return 0 end Random;", buf);
    Add("procedure Uniform*(): real; begin return 0.0 end Uniform;", buf);
    Add("procedure Roll*(n: integer): integer; begin return 0 end Roll;", buf);
    Add("procedure Randomize*; begin end Randomize;", buf);
    Add("end Random.", buf)
  else
    copy("module Timer; procedure Now*(): integer; begin return 0 end Now; end Timer.", buf)
  end
end Small;

(*@ purpose: Интерфейс Machine -- низкий уровень для модулей вида system (docs/KERNEL.md,
      раздел 3): адреса, память, порты, команды процессора. Тела процедур даёт okc (IrSystem).
    pre 20: len(buf) >= MaxText
    modifies: buf
    example: Machine(buf) даёт текст модуля Machine
*)
procedure Machine(var buf: array of char);
begin
  assert(len(buf) >= MaxText, 20);
  copy("module Machine;", buf);
  Add("procedure Adr*(var x: integer): longint; begin return 0 end Adr;", buf);
  Add("procedure Get8*(a: longint): longint; begin return 0 end Get8;", buf);
  Add("procedure Get16*(a: longint): longint; begin return 0 end Get16;", buf);
  Add("procedure Get32*(a: longint): longint; begin return 0 end Get32;", buf);
  Add("procedure Get64*(a: longint): longint; begin return 0 end Get64;", buf);
  Add("procedure Put8*(a, v: longint); begin end Put8;", buf);
  Add("procedure Put16*(a, v: longint); begin end Put16;", buf);
  Add("procedure Put32*(a, v: longint); begin end Put32;", buf);
  Add("procedure Put64*(a, v: longint); begin end Put64;", buf);
  Add("procedure ProcAdr*(p: longint): longint; begin return 0 end ProcAdr;", buf);
  Add("procedure Copy*(src, dst, n: longint); begin end Copy;", buf);
  Add("procedure Fill*(dst, n, b: longint); begin end Fill;", buf);
  Add("procedure In8*(port: integer): integer; begin return 0 end In8;", buf);
  Add("procedure In16*(port: integer): integer; begin return 0 end In16;", buf);
  Add("procedure In32*(port: integer): integer; begin return 0 end In32;", buf);
  Add("procedure Out8*(port, v: integer); begin end Out8;", buf);
  Add("procedure Out16*(port, v: integer); begin end Out16;", buf);
  Add("procedure Out32*(port, v: integer); begin end Out32;", buf);
  Add("procedure Cli*; begin end Cli; procedure Sti*; begin end Sti;", buf);
  Add("procedure Hlt*; begin end Hlt; procedure Pause*; begin end Pause;", buf);
  Add("procedure ReadCR*(n: integer): longint; begin return 0 end ReadCR;", buf);
  Add("procedure WriteCR*(n: integer; v: longint); begin end WriteCR;", buf);
  Add("procedure Lgdt*(a: longint); begin end Lgdt; procedure Lidt*(a: longint); begin end Lidt;",
    buf);
  Add("procedure Invlpg*(a: longint); begin end Invlpg; procedure Ltr*(s: integer); begin end Ltr;",
    buf);
  Add("procedure RdMsr*(n: longint): longint; begin return 0 end RdMsr;", buf);
  Add("procedure WrMsr*(n, v: longint); begin end WrMsr;", buf);
  Add("procedure Rdtsc*(): longint; begin return 0 end Rdtsc;", buf);
  Add("procedure Switch*(var from: longint; next: longint); begin end Switch;", buf);
  Add("procedure Call*(fn, arg: longint); begin end Call;", buf);
  Add("procedure CallIP*(fn: longint; i: integer; p: longint); begin end CallIP;", buf);
  Add("procedure CallPI*(fn, p: longint; i: integer): longint; begin return 0 end CallPI;", buf);
  Add("procedure Roots*(): longint; begin return 0 end Roots;", buf);
  Add("procedure Trap*(kind, code: integer; name: longint; line: integer); begin end Trap;", buf);
  Add("procedure Syscall*(n, a, b, c, d: longint): longint; begin return 0 end Syscall;", buf);
  Add("procedure SysEntry*(): longint; begin return 0 end SysEntry;", buf);
  Add("procedure SysStack*(top: longint); begin end SysStack;", buf);
  Add("procedure User*(ip, sp, cs, ss: longint); begin end User;", buf);
  Add("end Machine.", buf)
end Machine;

(*@ purpose: Записать в buf текст интерфейса стандартного модуля номер i.
    pre 20: (i >= 0) & (i < Count)
    pre 21: len(buf) >= MaxText
    modifies: buf
    example: Get(0, buf) даёт текст модуля Out
*)
procedure Get*(i: integer; var buf: array of char);
begin
  assert((i >= 0) & (i < Count), 20);
  assert(len(buf) >= MaxText, 21);
  if i <= 1 then Streams(i = 0, buf)
  elsif i = 2 then In(buf)
  elsif i = 3 then Str(buf)
  elsif i = 4 then Files(buf)
  elsif i <= 6 then Math(i = 6, buf)
  elsif i <= 11 then Small(i - 7, buf)
  else Machine(buf)
  end
end Get;

end StdText.
