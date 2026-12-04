(*@ module: KIdle
    kind: system
    purpose: Что делать KTask, когда все задачи ждут (docs/KERNEL.md, раздел 12): в ядре и на
      Linux будить их некому, это взаимная блокировка (K-19). В процессе тот же интерфейс
      даёт kernel/user/KIdle.m: процесс спит в ядре, пока его не разбудит другой процесс.
*)
module KIdle;

(*@ purpose: Все задачи ждут: истина -- их могли разбудить извне (проверить условия снова),
      ложь -- взаимная блокировка.
    post 60: ~result
    modifies: -
    example: if ~Idle() then ловушка deadlock end
*)
procedure Idle*(): boolean;
  var result: boolean;
begin
  result := false;
  assert(~result, 60);
  return result
end Idle;

end KIdle.
