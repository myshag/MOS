#!/usr/bin/env python3
"""Сколько токенов Claude занимает каждое ключевое слово Оберона в верхнем и строчном регистре.

Нужен ANTHROPIC_API_KEY. Запуск: python3 tools/kwtokens.py [модель]
Метод: считаем токены текста " <слово>" (с пробелом, как в коде) и вычитаем накладные
расходы пустого сообщения, измеренные на двух разных вставках.
"""
import json, os, sys, urllib.request

MODEL = sys.argv[1] if len(sys.argv) > 1 else "claude-sonnet-4-5"
KEY = os.environ["ANTHROPIC_API_KEY"]
WORDS = """ARRAY BEGIN BY CASE CONST DIV DO ELSE ELSIF END FOR IF IMPORT IN MOD MODULE NIL OF OR
POINTER PROCEDURE RECORD REPEAT RETURN THEN TO TYPE UNTIL VAR WHILE ASSERT TRUE FALSE
INTEGER BOOLEAN CHAR LONGINT""".split()

def count(text):
    req = urllib.request.Request(
        "https://api.anthropic.com/v1/messages/count_tokens",
        data=json.dumps({"model": MODEL, "messages": [{"role": "user", "content": text}]}).encode(),
        headers={"x-api-key": KEY, "anthropic-version": "2023-06-01",
                 "content-type": "application/json"})
    return json.load(urllib.request.urlopen(req))["input_tokens"]

# Слово повторяется 10 раз через пробел: (n(10 слов) - n(1 слово)) / 9 -- без накладных расходов.
def per_word(w):
    return (count(" ".join([w] * 10)) - count(w)) / 9

rows = [(w, per_word(w), per_word(w.lower())) for w in WORDS]
print("слово        ВЕРХНИЙ  строчный")
for w, up, lo in rows:
    print(f"{w:<12} {up:7.2f}  {lo:7.2f}" + ("   <-- дороже" if up > lo + 0.5 else ""))
print("\nСумма:", sum(r[1] for r in rows), "против", sum(r[2] for r in rows))
