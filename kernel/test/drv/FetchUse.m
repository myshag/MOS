(*@ module: FetchUse
    kind: main
    purpose: Клиент TFTP поверх сервиса Net (docs/KERNEL.md, раздел 20): скачать с сервера
      TFTP QEMU (10.0.2.2:69, файлы каталога Fetch.tftp) файл story.txt в два блока
      (512 + 188 байтов), напечатать код, длину, первую и последнюю строки файла; затем
      запросить несуществующий missing.txt (сервер отвечает ERROR 1).
*)
module FetchUse;

import Out, Tftp;

var
  err, n: integer;
  buf: array 2048 of char;

(*@ purpose: Напечатать строку buf с from до перевода строки или до n.
    pre 20: (from >= 0) & (n <= len(buf))
    modifies: io
    example: Line(0) -- "line 1 of the tftp story..."
*)
procedure Line(from: integer);
  var j: integer;
begin
  assert((from >= 0) & (n <= len(buf)), 20);
  j := from;
  (*@ invariant -: buf[from..j) напечатаны
      variant: n - j
  *)
  while (j < n) & (buf[j] # 0AX) do Out.Char(buf[j]); inc(j) end;
  Out.Ln
end Line;

(*@ purpose: Начало последней строки buf[0..n) (за последним переводом строки перед
      завершающим знаком); нет такого -- 0.
    pre 20: (n >= 0) & (n <= len(buf))
    post 60: (result >= 0) & (result <= n)
    modifies: -
    example: Last() = 600 при n = 700 и строках по 100 знаков
*)
procedure Last(): integer;
  var j, result: integer;
begin
  assert((n >= 0) & (n <= len(buf)), 20);
  j := n - 2;
  (*@ invariant -: в buf(j..n-1) нет перевода строки
      variant: j
  *)
  while (j >= 0) & (buf[j] # 0AX) do dec(j) end;
  result := 0;
  if j >= 0 then result := j + 1 end;
  assert((result >= 0) & (result <= n), 60);
  return result
end Last;

begin
  err := Tftp.Fetch("story.txt", buf, n);
  Out.String("fetch err "); Out.Int(err, 0); Out.Ln;
  Out.String("bytes "); Out.Int(n, 0); Out.Ln;
  Line(0); Line(Last());
  err := Tftp.Fetch("missing.txt", buf, n);
  Out.String("missing err "); Out.Int(err, 0); Out.Ln
end FetchUse.
