import BSV2.PolyTapePlan
import BSV2.PolyTapeQuery
import BSV2.LunaSpacePolyEmit

/-! The public order of words for a rectangular multiplication plan. -/
namespace BSV2.Appendix.Product.Tape
open BSV2.Appendix.Gen.Emit RAM
noncomputable section

namespace Plan
variable {R : Type}

def layerWords (P : Plan R) := (3*P.depth*P.width*6)*2

def length (P : Plan R) := 2 + P.layerWords + (P.width*2^32)*2

def datum {b : ℕ} (P : Plan (ZMod b)) (n : ℕ) :=
  if n=0 then P.width else if n=1 then P.depth else
  let d := n-2
  if d < P.layerWords then
    let t := d/2
    let i := t/6/P.width
    let o := t/6%P.width
    let j := t%6
    if d%2=0 then (P.layer i o j).coeff.val else (P.layer i o j).src
  else
    let t := d-P.layerWords
    let o := t/2/(2^32)
    let j := t/2%(2^32)
    if t%2=0 then (P.pairs o j).1 else (P.pairs o j).2

end Plan

structure Produced {b : ℕ} (P : ℕ → Plan (ZMod b)) : Prop where
  width : ∀ {Y : Type} {Δ : Gen.Emit.Frame Y} {f : Y → ℕ}, Live origin Δ f →
    Brief Δ (fun y => (P (f y)).width)
  depth : ∀ {Y : Type} {Δ : Gen.Emit.Frame Y} {f : Y → ℕ}, Live origin Δ f →
    Brief Δ (fun y => (P (f y)).depth)
  layer : ∀ {Y : Type} {Δ : Gen.Emit.Frame Y} {f : Y → ℕ}, Live origin Δ f →
    ∀ {i o j : Y → ℕ}, Brief Δ i → Brief Δ o → Brief Δ j →
      Query Δ (fun y => (P (f y)).layer (i y) (o y) (j y))
  pairs : ∀ {Y : Type} {Δ : Gen.Emit.Frame Y} {f : Y → ℕ}, Live origin Δ f →
    ∀ {o j : Y → ℕ}, Brief Δ o → Brief Δ j →
      Brief Δ (fun y => ((P (f y)).pairs (o y) (j y)).1) ∧
      Brief Δ (fun y => ((P (f y)).pairs (o y) (j y)).2)

end
end BSV2.Appendix.Product.Tape
