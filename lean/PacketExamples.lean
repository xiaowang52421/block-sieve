import BSV2.SweepMeaning

/-! Cross-check the two evaluators on identical factor pages against
direct divisor sums. Small profiles supply independent packing constants
at the sample interface. Large is not asserted for these tests.
The large lookup array is represented extensionally by its verified
digit reduction, whose actual builder is tested in PrefixExamples. -/
open BSV2 BSV2.RAM BSV2.RAM.Packets BSV2.RAM.Prefix

def noise : Mem := fun i => 42+i%13

def directCoefficient (m b : Nat) (F G : Nat → Nat) (v : Nat) : Nat := Id.run do
  let mut z := 0
  for d in [1:m+1] do
    if v%d == 0 && v/d ≤ m then z := (z+F d*G (v/d))%b
  return z

def checkProduct (m v b cap : Nat) (mode : Bool) : IO (Nat × Nat × Nat) := do
  let n := m*m+1
  let z := 16
  let R := 2^z
  let stride := 25
  let slots := stride*cap
  let limit := R^slots
  let h := Nat.clog 2 (2*z*slots)
  let x₀ := 3
  let y₀ := x₀+m+1
  let t := y₀+m+1
  let lo := t+m+2
  let hi := lo+Factors.span n
  let D := Factors.address hi n v
  let x := hi+Factors.span n
  let y := x+capacity n
  let r := y+capacity n
  let a := r+limit
  let w := a+capacity n+1
  let F := fun j => (j*j+2*j+v+j/5+1)%b
  let G := fun j => (j*j*3+j+v/3+j/2+3)%b
  let scalar := (v/2+v/5+1)%b
  let actual := if mode then fun j => if j == 1 then scalar else 0 else F
  let mem : Mem := fun j =>
    if x₀<j ∧ j≤x₀+m then F (j-x₀) else if y₀<j ∧ j≤y₀+m then G (j-y₀) else noise j
  let pre := Sieve.preSieve.eval mem (push (push noise m) t)
  let low := Factors.factor.eval pre.out (Factors.regs noise lo n 0 m t)
  let high := Factors.factor.eval low.out (Factors.regs noise hi n (v-1) v t)
  let reg := fun addr g => frame noise [m,lo,n,addr,g,stride,z,slots,limit]
  let left := create.eval high.out (reg x x₀)
  let right := create.eval left.out (reg y y₀)
  let init := zeroTable.eval right.out (reg a 0)
  unless pre.valid && low.valid && high.valid && left.valid && right.valid && init.valid do
    throw <| IO.userError "invalid preparation"
  let start : Mem := fun j => if r ≤ j ∧ j < a then Radix.trim R b (j-r) else init.out j
  let len := start (Factors.line D (start D)+1)
  let arg := if mode then scalar else x
  let profile := fun L => frame noise [arg,len,D,v,n,m,L,7,cap,stride,z,y,a,r,w,b,h,2^h,
    radix n,stackBase n w]
  let packet := (dispatch mode b).eval start (profile 64)
  let direct := (exceptional mode b).eval start (profile 64)
  let emergency := (dispatch mode b).eval start (profile 0)
  let expected := directCoefficient m b actual G v
  let mut tests := 0
  for out in [packet,direct,emergency] do
    unless out.valid && out.out w == expected do
      throw <| IO.userError s!"product m={m} v={v} b={b} cap={cap} atom={mode} got {out.out w}, expected {expected}"
    for k in [0,D,x,y,r,a-1,a+capacity n,w+scratchSize n] do
      unless out.out k == start k do throw <| IO.userError "unrelated memory changed"
    let result := drain.eval out.out (reg a r)
    unless result.valid do throw <| IO.userError "invalid reverse scan"
    for i in [1:m+1] do
      let ref := if v%i == 0 then directCoefficient m b actual G (v/i) else 0
      let got := result.out (location a n i 0)%R
      unless got == ref do
        throw <| IO.userError s!"return m={m} v={v} b={b} cap={cap} atom={mode} i={i} got {got}, expected {ref}"
      tests := tests+1
  unless emergency.ticks == direct.ticks+66 do throw <| IO.userError s!"branch charge {emergency.ticks-direct.ticks}"
  return (tests,packet.ticks,direct.ticks)

def main : IO Unit := do
  let mut cnt := 0
  let mut fields := 0
  let mut tp := 0
  let mut td := 0
  for (m,v,cap) in [(2,1,1),(4,3,2),(7,6,3),(8,63,4),(12,120,4),(18,315,6),(24,480,8)] do
    for b in [2,3,6] do
      for mode in [false,true] do
        let (tests,p,d) ← checkProduct m v b cap mode
        fields := fields+tests
        tp := tp+p
        td := td+d
        cnt := cnt+1
  IO.println s!"PASS {cnt} profiles, {3*cnt} outer coefficients, {fields} reverse values, packet ticks {tp}, direct ticks {td}"
