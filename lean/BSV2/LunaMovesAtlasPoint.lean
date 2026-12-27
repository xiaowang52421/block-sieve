import BSV2.LunaMovesLower
import BSV2.LunaMovesCalcTests
import BSV2.GenGridNumber

/-! The actual forward shear successor is readable one axis at a time. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Sync Tensor SparseCount
variable {A : Type} {Γ : Scope A} {m β : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)} {h : Atlas Γ U}
  {T : ∀ x i, Match (I x i)} {Y : ∀ x, Address (I x)}
  {k : ∀ x, Fin ((m x + 1)^(β x))}

theorem Atlas.Point.move (q : h.Point Y) (v : h.Pairing T)
    (cβ : Calc Γ β) (hβ : Short Γ.toFrame β)
    (hw : Wide Γ.toFrame (fun x => (m x + 1)^(β x)))
    (ck : Calc Γ (fun x => (k x).val)) :
    h.Point (fun x => SparseCount.next (pairPlan (pairs (T x))) (Y x) (codeDecode (k x))) := by
  classical
  intro B Δ f t j cj
  let D := h.atAxis t (j:=j) cj
  have d : D.Known (fun y => Y (f y) (j y)) := q t cj
  have e : Edges D (fun y => T (f y) (j y)) := by
    intro C Θ g r i ci
    exact v (t.trans r) (j:=fun z => j (g z)) (cj.scope r) (i:=i) ci
  have l := e.lowerKnown d
  have s := Detect.moveAxis (k:=fun y => k (f y)) (i:=j)
    (h.count.scope t) (cβ.scope t) (t.short hβ) (t.wide hw) (ck.scope t) cj
  change D.Known (fun y => SparseCount.next (pairPlan (pairs (T (f y)))) (Y (f y))
    (codeDecode (k (f y))) (j y))
  apply (s.ite l.calc d.calc).congr
  intro y
  by_cases hj : j y ∈ codeSet (codeDecode (k (f y)))
  · simp [SparseCount.next, pairPlan, pairs, hj]
  · simp [SparseCount.next, pairPlan, pairs, hj]

end BSV2.RAM.Gen

