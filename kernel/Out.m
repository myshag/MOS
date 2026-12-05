(*@ module: Out
    kind: io
    purpose: Стандартный вывод в ядре -- порт COM1: тот же интерфейс, что у Out obc, без
      вещественных (Real, LongReal, Fixed -- позже); заменяет интерфейс из StdText.
*)
module Out;

import Serial;

(*@ purpose: Вывести знак c.
    modifies: io
    example: Char("A")
*)
procedure Char*(c: char);
begin
  Serial.Put(Serial.Com1, c)
end Char;

(*@ purpose: Вывести знаки s до 0X.
    modifies: io
    example: String("hello")
*)
procedure String*(s: array of char);
begin
  Serial.Text(Serial.Com1, s)
end String;

(*@ purpose: Вывести целое n справа в поле ширины w.
    modifies: io
    example: Int(42, 4) -- "  42"
*)
procedure Int*(n, w: integer);
begin
  Serial.Number(Serial.Com1, n, w)
end Int;

(*@ purpose: Вывести длинное целое n справа в поле ширины w.
    modifies: io
    example: LongInt(-1, 0) -- "-1"
*)
procedure LongInt*(n: longint; w: integer);
begin
  Serial.Number(Serial.Com1, n, w)
end LongInt;

(*@ purpose: Перевести строку.
    modifies: io
    example: Ln
*)
procedure Ln*;
begin
  Serial.Put(Serial.Com1, 0AX)
end Ln;

end Out.
