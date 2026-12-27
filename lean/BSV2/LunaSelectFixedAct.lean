import BSV2.PolyFixedBase
import BSV2.LunaReachPolyProduced
import BSV2.LunaMovesPolySchool

/-! Query the scalar action on a stored vector one tap at a time. -/
namespace BSV2.Appendix.Product.Tape.Fixed

open BSV2.Appendix.Gen.Emit RAM Finset
variable {X : Type} {Γ : Gen.Emit.Frame X} {b l : ℕ} [NeZero b]
  {U W a i o j : X → ℕ} {v : X → ℕ → ZMod b}

theorem source_coeff (hW : Brief Γ W) (ha : Brief Γ a) (hj : Brief Γ j)
    (hv : ∀ x, VecAt (Γ.mem x) (a x) (W x) (v x)) :
    Coeff Γ (fun x => source (W x) (v x) (j x)) := by
  refine ⟨?_, (Bound.const b).mono (fun _ => (ZMod.val_lt _).le)⟩
  apply (hj.num.less hW.num).casesOn
  · intro Y Δ f p hh
    have hr : Quick Δ (fun y => ((v (f y)) (j (f y))).val) :=
      (((ha.scope p).add (hj.scope p)).num).read
        (fun y => by rw [p.memory y]; exact hv (f y) (j (f y)) (hh y))
        ((Bound.const b).mono (fun _ => (ZMod.val_lt _).le))
    exact hr.congr (fun y => by simp [source, hh y])
  · intro Y Δ f p hh
    exact (Quick.const 0).congr (fun y => by simp [source, hh y])

theorem tap_coeff {t : X → Tap (ZMod b)} (hW : Brief Γ W) (ha : Brief Γ a)
    (ht : Query Γ t) (hv : ∀ x, VecAt (Γ.mem x) (a x) (W x) (v x)) :
    Coeff Γ (fun x => (t x).eval (W x) (v x)) :=
  (show Coeff Γ (fun x => (t x).coeff) from ht.coeff).mul
    (source_coeff hW ha ht.src hv)

theorem act_coeff (hl : l=2 ∨ l=3) (hU : Brief Γ U) (hi : Brief Γ i)
    (ha : Brief Γ a) (ho : Brief Γ o)
    (hv : ∀ x, VecAt (Γ.mem x) (a x) (width (U x)) (v x)) :
    Coeff Γ (fun x => act (width (U x)) (front l (U x) (i x)) (v x) (o x)) := by
  have ht (k : ℕ) : Coeff Γ (fun x =>
      (front l (U x) (i x) (o x) k).eval (width (U x)) (v x)) :=
    tap_coeff (brief_width hU) ha (front_query hl hU hi ho (.const k)) hv
  have hs := (((((ht 0).add (ht 1)).add (ht 2)).add (ht 3)).add (ht 4)).add (ht 5)
  simpa only [act, sum_range_succ, sum_range_zero, zero_add] using hs

end BSV2.Appendix.Product.Tape.Fixed
