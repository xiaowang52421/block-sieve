import BSV2.RAMImage
import BSV2.RAMTilePass

/-! Executable checks for real bit-plane words, address generation,
transpose, the in-place classical transform and the two gate modes. -/
open BSV2 BSV2.RAM BSV2.RAM.Planes BSV2.Packed.Bits

def wdata (b x y : Nat) := (7*x + 11*y + (x+2*y)^2 + 31) % b

def sampleMatrix (b k : Nat) : Ix k → V b (2^k) :=
  fun x y => (wdata b x.val y.val : ZMod b)

def packedInput (b k d : Nat) : Mem := fun z =>
  if h : z-d < 2^k then encode (sampleMatrix b k ⟨z-d,h⟩) else 12345

def traceCheck (tr : Trace Mem) (B time : Nat) : IO Unit := do
  unless tr.valid && tr.peak ≤ B && tr.ticks ≤ time do
    throw <| IO.userError s!"trace exceeded budget, peak {tr.peak} of {B}, ticks {tr.ticks} of {time}"

def rowsCheck (b k : Nat) [NeZero b] : IO Nat := do
  let d := 13
  let mem := packedInput b k d
  let s : Mem := fun _ => 947
  let n := 2^k
  let cap := 2^((b+1)*n)+d+2*n
  let tr := (Tile.transpose b).eval mem (Tile.indices s k d)
  let sh := (Cube.transform b).eval mem (Cube.indices s n d k)
  traceCheck tr cap (Tile.time b k)
  traceCheck sh cap (Cube.time b k)
  for i in List.range n do
    let a := encode (b:=b) (L:=n) (fun j => (wdata b j.val i : ZMod b))
    let u := encode (b:=b) (L:=n) (fun j =>
      ((List.range n).foldl (fun z x => if i &&& x = i then z + wdata b x j.val else z) 0 : Nat))
    unless tr.out (d+i) == a && sh.out (d+i) == u do
      throw <| IO.userError s!"matrix failure b={b}, k={k}, row={i}"
  return 2*n*n

def gatesCheck (b : Nat) [NeZero b] : IO Nat := do
  let a : V b 7 := fun i => (i.val+5:Nat)
  let c : V b 7 := fun i => (2*i.val+7:Nat)
  let op : Fin 2 → Tape.Row b := fun j =>
    if j.val = 0 then ⟨.linear 2 3,0,1⟩ else ⟨.product,0,2⟩
  let mem : Mem := fun i => if i < 8 then Tape.records op i else
    if i = 8 then encode a else if i = 9 then encode c else 53
  let tr := (Tape.run b).eval mem (Tape.regs (fun _ => 137) 7 0 8 2 2)
  traceCheck tr (2^(b*7)) (3+2*Tape.perGate b)
  let out : V b 7 := fun i => 2*a i+3*c i
  unless tr.out 10 == encode out && tr.out 11 == encode (a*out) do
    throw <| IO.userError s!"gate failure b={b}"
  return 14

def main : IO Unit := do
  let mut checked := 0
  for b in [2,3,4,6,12] do
    if h : b ≠ 0 then
      let _ : NeZero b := ⟨h⟩
      for k in List.range 5 do
        checked := checked + (← rowsCheck b k)
      if b ≤ 4 then
        checked := checked + (← gatesCheck b)
    else throw <| IO.userError "invalid modulus"
  IO.println s!"PASS {checked} coefficients in packed kernels"
