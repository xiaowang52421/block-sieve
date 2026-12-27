import BSV2.RAMFallback

/-! Executable tests of the fixed direct program. This file is separate
from the theorem audit. The independent reference expands every ij ≤ q. -/
open BSV2.RAM

def sample (a i : Nat) := (a * (i+5)^2 + (i+13)^3 + (a+i)*9) % 103
def prefixAt (a b q : Nat) :=
  ((List.range q).foldl (fun x i => x + sample a (i+1)) 0) % b

def inputMemory (n a d b addr : Nat) :=
  let q := entry n (addr/3)
  if addr/3 = 0 || slots n < addr/3 then 431
  else match addr%3 with
    | 0 => prefixAt a b q
    | 1 => prefixAt d b q
    | _ => 379

def reference (a d b q : Nat) :=
  ((List.range q).foldl (fun sum i =>
    sum + sample a (i+1)*prefixAt d b (q/(i+1))) 0) % b

def main : IO Unit := do
  let mut runs := 0
  let mut queries := 0
  for b in [2,3,4,6,12,35,97] do
    for n in List.range 81 ++ [97,99,100,101,127,143,144,145,255,256,257] do
      let a := 3*n+b+29
      let d := 4*b+2*n+73
      let tr := (fallback b).eval (inputMemory n a d b) (push (fun _ => 173) n)
      unless tr.valid && tr.peak < 2^wordBits n (wordFactor b) && tr.ticks ≤ directTime n do
        throw <| IO.userError s!"trace failure b={b}, n={n}"
      for i in List.range (slots n) do
        let q := entry n (i+1)
        let got := tr.out (cell 2 (i+1))
        let want := reference a d b q
        unless got == want do
          throw <| IO.userError s!"wrong b={b}, n={n}, q={q}, result={got}, reference={want}"
        queries := queries+1
      runs := runs+1
  IO.println s!"PASS {runs} complete runs, {queries} output coefficients"
