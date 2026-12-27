import BSV2.RAMDotIndexed

/-! Read the row activity bit before entering the sum. Inactive rows emit a genuine zero and no terms are requested. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

def visits (P : Prop) [Decidable P] (n : ℕ) := if P then n else 0

theorem Work.guarded {P : X → Prop} [DecidablePred P] {F : ∀ x, Fin (n x) → V b (L x)}
    (ha : Frozen Γ a) (hn : Quick Γ n) (hp : Test Γ P)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (term : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : ∀ y, Fin (n (f y))⦄, Frozen Δ (fun y => (i y).val) → (∀ y, P (f y)) →
      (∀ y, Keeps (a (f y)) 1 (Γ.mem (f y)) (Δ.mem y)) →
      PackedQuery Δ (fun y => F (f y) (i y))) :
    Work Γ (fun x => visits (P x) (n x)) (fun x m => Keeps (a x) 1 (Γ.mem x) m ∧
      Rep (if P x then ∑ i, F x i else 0) (m (a x))) := by
  let G x i := if hi : i<n x then F x ⟨i,hi⟩ else (0 : V b (L x))
  have e x : (∑ i ∈ range (visits (P x) (n x)), G x i) = if P x then ∑ i, F x i else 0 := by
    unfold visits
    split
    · rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by simp only [G,i.isLt,↓reduceDIte]
    simp
  apply Work.bind (hp.choose hn (.const 0))
  intro Y Δ f t c
  refine (Work.accumulate (F:=fun y => G (f y)) (ha.scope t.live)
    c (hl.scope t.live) (t.live.wide hs) ?_).post ?_
  · intro Z Θ g u i ci hi H
    have h z := hi z
    have hx z : P (f (g z)) := by
      by_contra h0
      have ht := h z
      rw [ite_eq_right h0] at ht
      exact Nat.not_lt_zero _ ht
    have le z : i z < n (f (g z)) := by
      have he := h z
      rw [ite_eq_left (hx z)] at he
      exact he
    have keep z : Keeps (a (f (g z))) 1 (Γ.mem (f (g z))) (Θ.mem z) := by
      rw [← t.memory]
      exact H z
    exact (term (t.live.trans u) (i:=fun z => ⟨i z,le z⟩) ci hx keep).congr
      fun z => by simp only [G,le z,↓reduceDIte,Function.comp_apply]
  intro y w hw
  refine ⟨?_,?_⟩
  · rw [← t.memory]
    exact hw.1
  rw [← e (f y)]
  exact hw.2

end BSV2.RAM
