import BSV2.LunaReachPolyShapeBase
import BSV2.AppendixProductSpace

/-! Uniform computations of the size and row schedule. -/
namespace BSV2.Appendix.Product.Tape
open BSV2.Appendix.Gen.Emit ShortCost
variable {X : Type} {Γ : BSV2.Appendix.Gen.Emit.Frame X} {U i : X → ℕ} {l u : ℕ}

theorem brief_size (hl : l=2 ∨ l=3) (h : Brief Γ U) (hp : ∀ x, 0<U x)
    (hi : Brief Γ i) : Brief Γ (fun x => size l (U x) (i x)) := by
  have hs : Short Γ (fun x => size l (U x) (i x)) :=
    h.short.mono (fun x => (size_bound hl (hp x) (i x)).2)
  refine ⟨?_,hs⟩
  refine hi.steps (fun x j _ => size l (U x) j) h.num.wide
    (fun x j _ => (size_bound hl (hp x) j).2) h.num ?_
  intro Y Δ f p j hj hj' hv
  have hu : ∀ y, 0<size l (U (f y)) (j y) :=
    fun y => (size_bound hl (hp (f y)) _).1
  have hv' : Brief Δ (fun y => size l (U (f y)) (j y)) :=
    ⟨hv,(p.short h.short).mono (fun y => (size_bound hl (hp (f y)) _).2)⟩
  exact ((Quick.const 32).less (brief_bits hv' hu).num).choose
    (brief_degree hl hv' hu).num hv'.num

theorem rows_le (hl : l=2 ∨ l=3) (hu : 0<u) (j : ℕ) :
    rows l 1 u j ≤ u^2 := by
  have hv := volume_decreases hl 1 u j
  have hp := (size_bound hl hu j).1
  unfold volume at hv
  simp only [one_mul] at hv
  exact (Nat.le_mul_of_pos_right _ (pow_pos hp 2)).trans hv

theorem brief_rows (hl : l=2 ∨ l=3) (h : Brief Γ U) (hp : ∀ x, 0<U x)
    (hi : Brief Γ i) : Brief Γ (fun x => rows l 1 (U x) (i x)) := by
  have hs : Short Γ (fun x => rows l 1 (U x) (i x)) :=
    (h.short.raised 2).mono (fun x => rows_le hl (hp x) _)
  refine ⟨?_,hs⟩
  refine hi.num.fold hi.short (fun x j => rows l 1 (U x) j)
    ⟨_,h.num.wide.raised 2,fun x j _ => rows_le hl (hp x) j⟩
    (Quick.const 1) ?_
  intro Y Δ f p j hj hj' hv
  have hjb : Brief Δ j := ⟨hj,(p.short hi.short).mono (fun y => (hj' y).le)⟩
  have hu := brief_size hl (h.scope p) (fun y => hp (f y)) hjb
  have hpos : ∀ y, 0<size l (U (f y)) (j y) :=
    fun y => (size_bound hl (hp (f y)) _).1
  have hrad := brief_radix hl hu hpos
  exact ((Quick.const 32).less (brief_bits hu hpos).num).choose
    (hv.mul hrad.num) hv

end BSV2.Appendix.Product.Tape

