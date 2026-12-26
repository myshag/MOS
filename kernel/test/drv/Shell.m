(*@ module: Shell
    kind: main
    purpose: Оболочка команд в процессе кольца 3 над сервисами консоли (/dev/cons, модуль Cons)
      и сети (/dev/net, модуль Net) (docs/KERNEL.md, раздел 21): приглашение "mos> ", строка
      с клавиатуры с эхом и команды help, echo, mac, uptime, fetch (TFTP), exit.
    note: Клавиатура запускается (Cons.Start) до первого вывода: монитор QEMU начинает нажимать
      клавиши, как только в COM1 появился вывод. Вывод процесса копится по строкам (Serial),
      поэтому приглашение и эхо отдаются ядру сразу (Serial.Flush). Backspace (08X) стирает
      последний знак (эхо 08X, пробел, 08X), Enter (0AX) кончает строку. uptime не печатает
      время: в тесте оно не воспроизводимо. Устройства держат процессы сервисов; модули
      VKbd и VNet в образе оболочки нужны только заглушкам сервисов.
*)
module Shell;

import Cons, Net, Out, Serial, Tftp, Timer;

const
  Line = Cons.Line;     (* знаков строки вместе с завершающим 0X *)
  Room = 8192;          (* байтов файла команды fetch *)
  Bs = 08X; Enter = 0AX; Cr = 0DX; Del = 7FX;

type
  Text = array Line of char;

var
  line, word, arg: Text;     (* строка, первое слово, остаток за пробелами *)
  got: array Room of char;    (* файл команды fetch *)
  running: boolean;           (* оболочка работает *)
  err: integer;

(*@ purpose: Прочитать строку с клавиатуры в line до Enter с эхом: печатный знак выводится,
      Backspace стирает последний знак, Enter -- перевод строки; лишние знаки и прочие
      управляющие пропускаются. Ошибка сервиса -- пустая строка и конец работы.
    modifies: line, running, io
    example: ReadLine -- line = "echo hi" после клавиш e c h o spc h i ret
*)
procedure ReadLine;
  var c: char; n, code: integer; done: boolean;
begin
  n := 0; done := false;
  (*@ invariant -: line[0..n) -- набранные знаки, n < Line
      variant: -
  *)
  while ~done do
    c := Cons.Read(code);
    if code # Cons.ok then
      n := 0; done := true; running := false
    elsif (c = Enter) or (c = Cr) then
      Out.Ln; done := true
    elsif c = Bs then
      if n > 0 then dec(n); Out.Char(Bs); Out.Char(" "); Out.Char(Bs) end
    elsif (c >= " ") & (c < Del) & (n < Line - 1) then
      line[n] := c; inc(n); Out.Char(c)
    end;
    Serial.Flush
  end;
  line[n] := 0X
end ReadLine;

(*@ purpose: Разделить line: word -- первое слово (без ведущих пробелов), arg -- остаток
      строки за пробелами после него.
    pre 20: line[Line - 1] = 0X
    modifies: word, arg
    example: line = "  echo  hi there" -- word = "echo", arg = "hi there"
*)
procedure Split;
  var j, k: integer;
begin
  assert(line[Line - 1] = 0X, 20);
  j := 0;
  (*@ invariant -: line[0..j) -- пробелы
      variant: Line - j
  *)
  while (j < Line - 1) & (line[j] = " ") do inc(j) end;
  k := 0;
  (*@ invariant -: word[0..k) -- знаки слова до j
      variant: Line - j
  *)
  while (j < Line - 1) & (line[j] # 0X) & (line[j] # " ") do word[k] := line[j]; inc(k); inc(j) end;
  word[k] := 0X;
  (*@ invariant -: пропущены пробелы за словом до j
      variant: Line - j
  *)
  while (j < Line - 1) & (line[j] = " ") do inc(j) end;
  k := 0;
  (*@ invariant -: arg[0..k) -- знаки остатка до j
      variant: Line - j
  *)
  while (j < Line - 1) & (line[j] # 0X) do arg[k] := line[j]; inc(k); inc(j) end;
  arg[k] := 0X
end Split;

(*@ purpose: Строки a и b (до 0X или до конца массива) совпадают.
    modifies: -
    example: Same(word, "help") = true при word = "help"
*)
procedure Same(a, b: array of char): boolean;
  var j: integer; result: boolean;
begin
  j := 0;
  (*@ invariant -: a[0..j) = b[0..j), в них нет 0X
      variant: len(a) - j
  *)
  while (j < len(a)) & (j < len(b)) & (a[j] = b[j]) & (a[j] # 0X) do inc(j) end;
  result := ((j = len(a)) or (a[j] = 0X)) & ((j = len(b)) or (b[j] = 0X));
  return result
end Same;

(*@ purpose: Шестнадцатеричная цифра v (строчная).
    pre 20: (v >= 0) & (v < 16)
    modifies: -
    example: Digit(11) = "b"
*)
procedure Digit(v: integer): char;
  var result: char;
begin
  assert((v >= 0) & (v < 16), 20);
  if v < 10 then result := chr(ord("0") + v) else result := chr(ord("a") + v - 10) end;
  return result
end Digit;

(*@ purpose: Команда mac: напечатать адрес MAC карты (Net.Address) как 52:54:00:12:34:56.
    modifies: io
    example: Mac -- "mac 52:54:00:12:34:56"
*)
procedure Mac;
  var mac: Net.Addr; code, k, v: integer;
begin
  Net.Address(mac, code);
  if code = Net.ok then
    Out.String("mac ");
    for k := 0 to Net.Mac - 1 do
      if k > 0 then Out.Char(":") end;
      v := ord(mac[k]) mod 256; Out.Char(Digit(v div 16)); Out.Char(Digit(v mod 16))
    end
  else
    Out.String("mac err "); Out.Int(code, 0)
  end;
  Out.Ln
end Mac;

(*@ purpose: Команда uptime: часы процесса (Timer.Now) идут -- "uptime ok"; само время не
      печатается (в тесте оно не воспроизводимо).
    modifies: io
    example: Uptime -- "uptime ok"
*)
procedure Uptime;
begin
  if Timer.Now() >= 0 then Out.String("uptime ok") else Out.String("uptime err") end;
  Out.Ln
end Uptime;

(*@ purpose: Команда fetch: скачать файл arg с сервера TFTP (Tftp.Fetch) и напечатать его как
      есть (без перевода строки в конце -- добавить его); ошибка -- "fetch err код".
    modifies: got, io
    example: Fetch -- "welcome to mos" при arg = "motd.txt"
*)
procedure Fetch;
  var n, code, j: integer;
begin
  if arg[0] = 0X then
    Out.String("usage: fetch <file>"); Out.Ln
  else
    code := Tftp.Fetch(arg, got, n);
    if code = Tftp.ok then
      for j := 0 to n - 1 do Out.Char(got[j]) end;
      if (n > 0) & (got[n - 1] # Enter) then Out.Ln end
    else
      Out.String("fetch err "); Out.Int(code, 0); Out.Ln
    end
  end
end Fetch;

(*@ purpose: Исполнить команду word с аргументом arg; exit -- "bye" и конец работы.
    pre 20: word[0] # 0X
    modifies: got, running, io
    example: Command -- "unknown: foo" при word = "foo"
*)
procedure Command;
begin
  assert(word[0] # 0X, 20);
  if Same(word, "help") then
    Out.String("commands: help echo mac uptime fetch exit"); Out.Ln
  elsif Same(word, "echo") then
    Out.String(arg); Out.Ln
  elsif Same(word, "mac") then
    Mac
  elsif Same(word, "uptime") then
    Uptime
  elsif Same(word, "fetch") then
    Fetch
  elsif Same(word, "exit") then
    Out.String("bye"); Out.Ln; running := false
  else
    Out.String("unknown: "); Out.String(word); Out.Ln
  end
end Command;

begin
  Cons.Start(err); running := err = Cons.ok;
  if ~running then Out.String("cons err "); Out.Int(err, 0); Out.Ln end;
  (*@ invariant -: выполнены все строки до текущей; running -- не было exit и ошибки
      variant: -
  *)
  while running do
    Out.String("mos> "); Serial.Flush; ReadLine;
    if running then
      Split;
      if word[0] # 0X then Command end
    end
  end
end Shell.
