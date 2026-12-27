import BSV2.AppendixSampleFactoryDense
import BSV2.AppendixScaleFactorySliceSite

/-! Differential checks against the full scalar tensor map, without
splitting into two portions. Inputs outside hits are deliberately nonzero. -/
namespace BSV2.Appendix.Product.Sample
open RAM Machine Gen.Emit
open Scale.Compact.Chain.Factory Slice

private def rawSlice (w : Board) (b F bad : ℕ) (dims P stages : Array ℕ) : Mem :=
  let G := dims.size
  let U := P.size
  let d := w.ports
  let size := Scale.Compact.Chain.Factory.width G F U
  let lookup (mode j : ℕ) := if j%F < dims[j/F]! then matchWord mode (j/F) (j%F) else bad
  fun i =>
    if d.front ≤ i ∧ i < d.radix then P[i-d.front]!
    else if d.radix ≤ i ∧ i < w.reference then dims[i-d.radix]!
    else if w.reference ≤ i ∧ i < d.input then lookup 0 (i-w.reference)
    else if d.input ≤ i ∧ i < w.mirror then
      let off := i-d.input
      let stage := stages[off/size]!
      let j := off%size
      if j=0 then bad
      else if stage≠0 then
        if j≤G*F then lookup (stage-1) (j-1) else bad
      else if j≤G*F then
        let ax := (j-1)/F
        let x := (j-1)%F
        if x < dims[ax]! then sourceDigit dims ax x else bad
      else
        let q := j-1-G*F
        let ax := q/(F*U)
        let x := q/U%F
        if x < dims[ax]! then axisValue b ax x (q%U) else bad
    else bad

private def hitAt (dims : Array ℕ) (D j ell : ℕ) (neg : Bool) (x : ℕ) :=
  let on (flip : Bool) := ((List.range dims.size).filter fun i =>
    i/D == j && targetDigit dims x i == (if flip then i%2 else 1-i%2)).length
  ell == 0 && on (!neg) < on neg

private def sliceReference (b L k : ℕ) (dims P stages enabled : Array ℕ)
    (keep : ℕ → Bool) (adj rev : Bool) (g lane : ℕ) : Array ℕ :=
  let U := P.size
  let N := dims.toList.prod
  let x := Array.ofFn fun r : Fin (N*U) =>
    if adj && !keep (r.val/U) then 0 else scaleValue b L k g (r.val/U) (r.val%U) lane
  let flow := Slice.direction adj rev
  let seq := if flow then stages.reverse else stages
  let y := seq.foldl (fun y stage => Array.ofFn fun r : Fin (N*U) =>
    directStage b P dims enabled flow stage (fun i t => y[i*U+t]!) (r.val/U) (r.val%U)) x
  Array.ofFn fun r : Fin (N*U) => if !adj && !keep (r.val/U) then 0 else y[r.val]!

def runSlice (b l L k D j ell : ℕ) (P stages : Array ℕ) (mode : Mode)
    (neg adj rev : Bool) : IO Unit := do
  let dims := #[3,2,3]
  let G := dims.size
  let N := dims.toList.prod
  let F := 4
  let U := P.size
  let a := 11
  let n := stages.size/2
  let w := board a G F N U (2*n) k
  let src := siteBase w N U N k+1
  let B := 2^(denseBits a b L G F N U (2*n) k N ell)-1
  let bad := B+103
  let s : Mem := fun _ => bad
  let plan := Bank.standard b 0 (Nat.log 2 N)
  let raw := rawSlice w b F bad dims P stages
  let input : Mem := fun i =>
    if src ≤ i ∧ i < src+k*(N*U) then
      let q := i-src
      word L (scaleValue b L k (q/(N*U)) (q/U%N) (q%U))
    else raw i
  let keep := match mode with
    | .dense _ => fun _ => true
    | .scan => hitAt dims D j ell neg
  let axes := Array.ofFn fun i : Fin G =>
    match mode with
    | .dense flip => ((i.val/D == j) != flip).toNat
    | .scan => 1
  let V := ((List.range N).filter keep).length
  let cost (v : ℕ) :=
    let mono := 80+v*(Scale.factor b U*U)
    let shear := 118+173*U*v+U*v*((List.range (G+1)).map plan.unitTime).sum
    setup b G N U (2*n)+116+k*(36+76*(v*U)+(2*n)*max mono shear)+blankTime N U k
  let bound := siteOverhead k N U+tagTime n+cost N+
    (match mode with | .dense _ => 0 | .scan => 2+cost V)
  let trace := (mode.site b l plan.driver).eval input
    (Mode.siteRegs s plan a L G F N U n k N D j ell src neg adj rev)
  let out ← check B bound trace
  for i in [:w.ports.input] do
    unless out i == input i do throw <| IO.userError s!"raw input at {i}"
  for i in [:2*n] do
    unless out (w.ports.record G F U i) == i%2 do throw <| IO.userError "tag mismatch"
  for g in [:k] do
    let ref := Array.ofFn fun lane : Fin L =>
      sliceReference b L k dims P stages axes keep adj rev g lane.val
    for i in [:N*U] do
      unless out (src+g*(N*U)+i) == word L (fun lane => (ref[lane]!)[i]!) do
        throw <| IO.userError s!"output mismatch group={g} cell={i}"
  unless out (src-1) == bad && out (src+k*(N*U)) == bad do
    throw <| IO.userError "beyond site array"
  IO.println s!"D={D} j={j} V={V} k={k} neg={neg} adj={adj} rev={rev} ticks={trace.ticks} ok"

def sliceChecks : IO Unit := do
  for neg in [false,true] do
    for adj in [false,true] do
      for rev in [false,true] do
        runSlice 3 2 3 2 2 0 0 #[1,2] #[0,1,0,2] .scan neg adj rev
  for adj in [false,true] do
    runSlice 2 3 3 1 1 1 0 #[1] #[0,2] .scan true adj false
    runSlice 3 2 2 1 2 0 1 #[1,2] #[0,1] .scan false adj true
    runSlice 3 2 3 1 3 0 0 #[1,2] #[0,1,0,2] (.dense false) false adj false
    runSlice 3 2 3 1 3 0 0 #[1,2] #[0,1] (.dense true) false adj true
  runSlice 3 2 2 0 2 0 0 #[1,2] #[0,1] .scan false true true
  runSlice 3 2 2 2 2 0 0 #[1,2] #[] .scan false false false

end BSV2.Appendix.Product.Sample
