(*@ module: Err
    kind: io
    purpose: Вывод ошибок в ядре -- порт COM2: тот же интерфейс, что у Err obc, без
      вещественных (Real, LongReal, Fixed -- позже); заменяет интерфейс из StdText.
*)
module Err;

import Serial;

(*@ purpose: Вывести знак c.
    modifies: io
    example: Char("A")
*)
procedure Char*(c: char);
begin
  Serial.Put(Serial.Com2, c)
end Char;

(*@ purpose: Вывести знаки s до 0X.
    modifies: io
    example: String("hello")
*)
procedure String*(s: array of char);
begin
  Serial.Text(Serial.Com2, s)
end String;

(*@ purpose: Вывести целое n справа в поле ширины w.
    modifies: io
    example: Int(42, 4) -- "  42"
*)
procedure Int*(n, w: integer);
begin
  Serial.Number(Serial.Com2, n, w)
end Int;

(*@ purpose: Перевести строку.
    modifies: io
    example: Ln
*)
procedure Ln*;
begin
  Serial.Put(Serial.Com2, 0AX)
end Ln;

end Err.
