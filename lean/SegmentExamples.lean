import BSV2.RAMSegment
import BSV2.RAMPrefixRates

/-! Regression tests for actual sieve execution. Reference factorization
uses trial division, independently of the bitmap and segmented passes. -/
open BSV2 BSV2.RAM BSV2.RAM.Factors

def noise : Mem := fun i => 117 + i%79

def verifyPage (w : Mem) (d n v : Nat) : IO Nat := do
  let A := address d n v
  unless w (line A 0) == 1 && w (line A 0+1) == 1 && w (line A 0+2) == 0 &&
      w (line A 0+3) == 0 do
    throw <| IO.userError s!"bad sentinel n={n} v={v}"
  let mut cnt := 0
  let mut tau := 1
  let mut rest := v
  for p in [2:v+1] do
    if rest % p == 0 then
      let mut a := 0
      while rest % p == 0 do
        a := a+1
        rest := rest/p
      cnt := cnt+1
      tau := tau*(a+1)
      let l := line A cnt
      unless w l == v/rest && w (l+1) == tau && w (l+2) == p && w (l+3) == a do
        throw <| IO.userError s!"bad factor n={n} v={v} p={p} exponent={a}"
    if rest == 1 then break
  unless w A == cnt do throw <| IO.userError s!"bad count n={n} v={v}"
  return cnt

def exercise (n lo hi : Nat) : IO (Nat × Nat) := do
  let t := 3
  let d := t + n.sqrt + 1
  let s := Sieve.preSieve.eval noise (push (push noise n.sqrt) t)
  unless s.valid && s.ticks ≤ 18+82*n.sqrt*ell n do throw <| IO.userError "preSieve"
  let r := factor.eval s.out (regs noise d n lo hi t)
  unless r.valid && r.peak ≤ (n+2)^4 do throw <| IO.userError "factor bounds"
  unless r.ticks ≤ duration n lo hi do throw <| IO.userError "factor time"
  for a in [0:d] do
    unless r.out a == s.out a do throw <| IO.userError s!"modified bitmap at {a}"
  for a in [d+span n:d+span n+5] do
    unless r.out a == noise a do throw <| IO.userError s!"modified trailing word at {a}"
  let mut cnt := 0
  for v in [lo+1:hi+1] do
    cnt := cnt + (← verifyPage r.out d n v)
  return (hi-lo,cnt)

def preflight (n a : Nat) : IO (Nat × Nat) := do
  let d := scratch n
  let S := Cost.balanced n 1 a
  let lo := n - width n S
  let run := (Preparation.startOnly (.lit a)).eval noise (push noise n)
  unless run.valid && run.peak ≤ (n+2)^50 && run.ticks ≤ Preparation.prefixTime (fun _ => a) n do
    throw <| IO.userError s!"prefix trace failure n={n} a={a}"
  for i in [0:d] do
    unless run.out i == noise i do throw <| IO.userError s!"input damage at {i}"
  for i in [0:n.sqrt] do
    let b := Lookup.tagsAt d n S
    unless run.out (b+i) == Grid.inputTag S (i+1) &&
           run.out (b+n.sqrt+i) == Grid.outputTag n S (i+1) do
      throw <| IO.userError s!"tag failure n={n} S={S} at {i}"
  for i in [1:n.sqrt+1] do
    let _ ← verifyPage run.out (Preparation.bottom d n) n i
  for i in [lo+1:n+1] do
    let _ ← verifyPage run.out (Preparation.top d n) n i
  let e := Preparation.limitAddr d n
  unless run.out e == noise e do throw <| IO.userError s!"overrun n={n}"
  return (2*n.sqrt,n.sqrt+(n-lo))

def main : IO Unit := do
  let mut pages := 0
  let mut factors := 0
  let mut tests := 0
  for n in [1,2,4,9,15,16,17,24,25,47,49,64,81,97,125,169,210,256,511,512,729,1024,2310,6561] do
    for band in [(0,n.sqrt),(n-41,n),(n,n),(n/2-14,n/2)] do
      let (p,f) ← exercise n band.1 band.2
      tests := tests + 1
      pages := pages+p
      factors := factors+f
  IO.println s!"PASS {tests} segments, {pages} pages, {factors} prime-power rows"
  let mut tags := 0
  let mut allRows := 0
  for n in [1,2,8,15,16,24,37,65,99,121,180,255,256,361] do
    for a in [1,4,12] do
      let (q,k) ← preflight n a
      tags := tags+q
      allRows := allRows+k
  IO.println s!"PASS 42 integrated prefixes, {tags} tags and {allRows} full factorizations"
