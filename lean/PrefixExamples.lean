import BSV2.BundleRoot

/-! Small instances of the actual forward and reverse table commands.
The radix, stride, and truncation length are varied independently.
The reference scans divisors, without using either table recurrence. -/
open BSV2 BSV2.RAM BSV2.RAM.Prefix

def noise : Mem := fun x => 51+x%13

def referenceSlot (stride P d : Nat) : Nat := Id.run do
  let mut value := P
  let mut tail := d
  let mut slot := 0
  let mut place := stride
  for p in [2:P+1] do
    if value%p == 0 then
      let mut a := 0
      while value%p == 0 do
        a := a+1
        value := value/p
      while tail%p == 0 do
        slot := slot+place+1
        tail := tail/p
      place := place*(a+1)
    if value == 1 then break
  return slot

def packet (b R W v i : Nat) := Id.run do
  let mut x := 0
  for j in [0:W] do
    x := x*R + (v*(j+3) + (i+2)*(j*j+1) + j/3 + 1)%b
  return x

def exerciseTables (m b z stride count : Nat) : IO (Nat × Nat) := do
  let n := m*m+3
  let R := 2^z
  let lim := R^count
  let f := 4
  let t := f+m+2
  let d := t+m+2
  let q := d+Factors.span n
  let a := q+lim+1
  let input := fun v => (v*v*3+v*7+v/3+1)%b
  let mem : Mem := fun j => if f<j ∧ j≤f+m then input (j-f) else noise j
  let s := Sieve.preSieve.eval mem (push (push noise m) t)
  let r := Factors.factor.eval s.out (Factors.regs noise d n 0 m t)
  let reg := fun g => frame noise [m,d,n,a,g,stride,z,count,lim]
  let build := create.eval r.out (reg f)
  let init := zeroTable.eval r.out (reg 0)
  unless s.valid && r.valid && build.valid && init.valid &&
      build.ticks ≤ scanTime 125 n && init.ticks ≤ scanTime 11 n do
    throw <| IO.userError "invalid preparation or forward time"
  let mut pre : Mem := fun k =>
    if q ≤ k ∧ k < q+lim then Radix.trim R b (k-q) else init.out k
  let mut answer := Array.replicate (m+1) 0
  let mut rows := 0
  let mut reads := 0
  for v in [1:m+1] do
    let page := Factors.address d n v
    for i in [0:r.out page+1] do
      let P := r.out (Factors.line page i)
      let c := v/P
      let addr := location a n v i
      let x := packet b R count v i
      let mut expected := 0
      unless init.out addr == 0 do throw <| IO.userError "bad initialization"
      pre := write pre addr x
      for k in [1:P+1] do
        if P%k == 0 then
          let j := c*k
          expected := expected + input j * R^referenceSlot stride P k
          let val := x/R^referenceSlot stride P (P/k)%R
          answer := answer.set! j ((answer[j]!+val)%b)
          reads := reads+1
      unless build.out addr == expected%lim do
        throw <| IO.userError s!"bad forward m={m} v={v} i={i}"
      rows := rows+1
  let rev := drain.eval pre (reg q)
  unless rev.valid && rev.ticks ≤ scanTime 157 n do throw <| IO.userError "invalid drain"
  for v in [1:m+1] do
    let x := rev.out (location a n v 0)%R
    unless x == answer[v]! do
      throw <| IO.userError s!"bad transpose m={m} b={b} v={v} got {x}, expected {answer[v]!}"
    for i in [1:r.out (Factors.address d n v)+1] do
      unless rev.out (location a n v i) == 0 do throw <| IO.userError "bad drain"
  for k in [0,f+1,d,q,q+12,a-1,a+capacity n] do
    unless rev.out k == pre k do throw <| IO.userError "memory damage"
  return (rows,reads)

def testPrefix : IO Unit := do
  let mut cnt := 0
  let mut fields := 0
  for (R,b,W) in [(4,2,3),(8,3,3),(16,6,2)] do
    let r := (trimProgram b).eval noise (frame noise [3,R^W,R])
    unless r.valid && r.ticks ≤ 3+23*R^W do throw <| IO.userError "trim trace"
    for i in [0:R^W] do
      unless r.out (3+i) == Radix.trim R b i do throw <| IO.userError "trim value"
  for m in [1,2,7,16,30,48,65] do
    for (b,z,W) in [(2,2,5),(3,3,37),(6,4,180)] do
      let (rows,reads) ← exerciseTables m b z 13 W
      cnt := cnt+rows
      fields := fields+reads
  IO.println s!"PASS 832 trim entries, {cnt} bidirectional rows, {fields} divisor fields"

open BSV2.RAM.Packets

def exerciseTree (m v : Nat) : IO (Nat × Nat × Nat) := do
  let n := m*m
  let R := 8
  let b := 3
  let stride := 15
  let W := 720
  let lim := R^W
  let f := 4
  let t := f+m+2
  let d := t+m+2
  let high := d+Factors.span n
  let D := Factors.address high n v
  let r := high+Factors.span n
  let a := r+lim+1
  let o := a+capacity n
  let p := o+13
  let input := fun j => (7*j + j/3 + 2)%b
  let mem : Mem := fun j => if f<j ∧ j≤f+m then input (j-f) else noise j
  let s := Sieve.preSieve.eval mem (push (push noise m) t)
  let low := Factors.factor.eval s.out (Factors.regs noise d n 0 m t)
  let highRun := Factors.factor.eval low.out (Factors.regs noise high n (v-1) v t)
  let reg := fun g => frame noise [m,d,n,a,g,stride,3,W,lim]
  let build := create.eval highRun.out (reg f)
  let init := zeroTable.eval highRun.out (reg 0)
  unless s.valid && low.valid && highRun.valid && build.valid && init.valid do
    throw <| IO.userError "sieve or table failure"
  let mut pre : Mem := fun k =>
    if r ≤ k ∧ k < r+lim then Radix.trim R b (k-r) else init.out k
  let mut answer := Array.replicate (m+1) 0
  let mut hits := 0
  let mut misses := 0
  let mut splits := 0
  for i in [0:highRun.out D+1] do
    let P := highRun.out (Factors.line D i)
    for c in [1:v/P+1] do
      if (v/P)%c != 0 then continue
      if c > m then misses := misses+1
      else if c*P > m then splits := splits+1
      else hits := hits+1
      let x := packet b R W c (i+1)
      let offset := (c+i)%5
      let u : BSV2.Bundle.Node := ⟨i,c,offset⟩
      let pass := fun dest => frame noise [p,D,m,n,radix n,stride,16,pack n u,a,dest,3,r]
      let mut expected := 0
      for k in [1:P+1] do
        if P%k == 0 && c*k ≤ m then
          let j := c*k
          expected := expected + input j * R^(offset+referenceSlot stride P k)
          let res := x/R^(offset+referenceSlot stride P (P/k))%R
          answer := answer.set! j ((answer[j]!+res)%b)
      let rd := readTree.eval build.out (pass o)
      let sd := sendTree.eval pre (pass x)
      unless rd.valid && sd.valid && rd.out p == 0 && sd.out p == 0 do
        throw <| IO.userError s!"invalid traversal m={m} v={v} i={i} c={c}"
      unless rd.out o == expected do
        throw <| IO.userError s!"bad gather m={m} v={v} i={i} c={c}"
      unless rd.out (o+1) == build.out (o+1) && sd.out o == pre o do
        throw <| IO.userError "tree memory damage"
      pre := sd.out
  let rev := drain.eval pre (reg r)
  unless rev.valid do throw <| IO.userError "invalid reverse"
  for j in [1:m+1] do
    unless rev.out (location a n j 0)%R == answer[j]! do
      throw <| IO.userError s!"bad scatter m={m} v={v} j={j}"
  return (hits,misses,splits)

def main : IO Unit := do
  testPrefix
  let mut hits := 0
  let mut misses := 0
  let mut splits := 0
  for (m,v) in [(4,12),(8,64),(12,120),(18,315),(24,480),(32,840),(45,1890),(60,3600)] do
    let (a,b,c) ← exerciseTree m v
    hits := hits+a
    misses := misses+b
    splits := splits+c
  IO.println s!"PASS {hits} full roots, {misses} empty roots, {splits} split roots, both directions"
