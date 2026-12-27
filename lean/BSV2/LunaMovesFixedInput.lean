import BSV2.PolyFixedBase
import BSV2.AppendixProductAccess
import BSV2.AppendixFill

/-! Initialize the padded constant input of a fixed polynomial transform. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM ShortCost
variable {b : ℕ} [NeZero b] {X : Type} {Γ : Gen.Emit.Frame X}
  {U a p₀ : X → ℕ} {v : ∀ x, Fin (U x) → ZMod b}

private theorem short_width (h : Live origin Γ U) :
    Short Γ (fun x => width (U x)) := by
  have hu : Short Γ U := (Bound.identity Γ.control).mono (fun x => by
    rw [h.time x]
    change U x ≤ U x + 2
    omega)
  have hb : Short Γ (fun x => bits (U x)) :=
    (hu.add (.const 1)).mono (fun x => Nat.succ_le_succ (Nat.log_le_self _ _))
  unfold width
  exact ((Bound.const 2).mul
    (((((Bound.const (2^32)).mul (.const 1)).mul hu).mul (hb.raised 32))))

private theorem input_query (h : Live origin Γ U) (hp : Frozen Γ p₀)
    (hv : ∀ x, Machine.Raw (Γ.mem x) (p₀ x) (v x))
    (he : ∀ x, p₀ x + U x ≤ a x)
    {Y : Type} {Δ : Gen.Emit.Frame Y} {f : Y → X} (t : Live Γ Δ f)
    {i : Y → ℕ} (hi : Quick Δ i)
    (hk : ∀ y, Keeps (a (f y)) (width (U (f y))) (Γ.mem (f y)) (Δ.mem y)) :
    Quick Δ (fun y => (coefficient (U (f y)) (v (f y)) (i y)).val) := by
  have hU : Brief Δ (fun y => U (f y)) := live_brief (h.trans t)
  have hr (y) : Machine.Raw (Δ.mem y) (p₀ (f y)) (v (f y)) :=
    (hv _).transfer (hk y) (Or.inl (he _))
  have hc : Quick Δ (fun y => if i y < U (f y) then 1 else 0) := hi.lt hU.num
  have hs : Quick Δ (fun y => if (if i y < U (f y) then 1 else 0)=0
      then 0 else (coefficient (U (f y)) (v (f y)) (i y)).val) := by
    apply hc.branch
    · intro Z Ξ g q hy
      have hl (z) : i (g z) < U (f (g z)) := by
        simpa using hy z
      have heq (z) : Ξ.mem z (p₀ (f (g z)) + i (g z)) =
          (v (f (g z)) ⟨i (g z),hl z⟩).val := by
        rw [q.memory z]
        exact hr (g z) ⟨i (g z),hl z⟩
      have hw : Wide Ξ (fun z => (v (f (g z)) ⟨i (g z),hl z⟩).val) :=
        (Bound.const b).mono (fun _ => (ZMod.val_lt _).le)
      exact ((((hp t).add hi).scope q).read heq hw).congr (fun z => by
        rw [coefficient, dite_eq_left (hl z)])
    · intro Z Ξ g q hn
      exact .const 0
  exact hs.congr (fun y => by
    by_cases hy : i y < U (f y) <;> simp [hy, coefficient])

theorem «initialize» (h : Live origin Γ U) (ha : Frozen Γ a) (hp : Frozen Γ p₀)
    (hv : ∀ x, Machine.Raw (Γ.mem x) (p₀ x) (v x))
    (he : ∀ x, p₀ x + U x ≤ a x) :
    Task Γ (fun _ => 1) (fun x m => Keeps (a x) (width (U x)) (Γ.mem x) m ∧
      VecAt m (a x) (width (U x)) (coefficient (U x) (v x))) := by
  refine Task.fill ha (frozen_width h).num (fun _ => le_rfl)
    (Budget.short (short_width h) (fun _ => le_rfl))
    (fun x i => (coefficient (U x) (v x) i).val) ?_
  intro Y Δ f t i hi hil hk
  exact input_query h hp hv he t hi hk

end BSV2.Appendix.Product.Tape.Fixed

