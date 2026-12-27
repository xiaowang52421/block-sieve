import BSV2.RAMHankelWrite

/-! A rectangular output reduction with one accumulator per output word and a charged inner loop. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

variable {L M Q U a d src dst tmp cut : X → ℕ} {P : X → Plan b}
variable [NeZero b] {H : X → ℕ}
  {A : ∀ x, Fin (Q x) → Fin (U x) → Fin (H x) → V b (L x)}

theorem reduce (ha : Frozen Γ a) (hq : Quick Γ Q) (hu : Frozen Γ U) (hh : Frozen Γ H)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (term : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : ∀ y, Fin (Q (f y))⦄ ⦃j : ∀ y, Fin (U (f y))⦄ ⦃r : ∀ y, Fin (H (f y))⦄,
      Quick Δ (fun y => (i y).val) → Quick Δ (fun y => (j y).val) → Quick Δ (fun y => (r y).val) →
      (∀ y, Keeps (a (f y)) (Q (f y)*U (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      PackedQuery Δ (fun y => A (f y) (i y) (j y) (r y))) :
    Work Γ (fun x => Q x*U x*(H x+1)) (fun x w =>
      Keeps (a x) (Q x*U x) (Γ.mem x) w ∧ Vectors w (a x) (fun i j => ∑ r, A x i j r)) := by
  refine ((Work.indexed (a:=a) (C:=fun x _ => H x)
    (F:=fun x i => Rep (∑ r, A x i.divNat i.modNat r)) (hq.mul hu.num) ?_).post ?_).mono ?_
  · intro Y Δ f t i ci W
    refine Work.guarded (F:=fun y => A (f y) (i y).divNat (i y).modNat)
      ((ha.scope t).add ci) (hh t) (Test.constant True) (hl.scope t) (t.wide hs) ?_
    intro Z Θ g v r cr _ T
    obtain ⟨cj,ck⟩ := (ci v).splitDigit (i:=fun z => i (g z)) (hu (t.trans v))
    refine term (t.trans v) (i:=fun z => (i (g z)).divNat)
      (j:=fun z => (i (g z)).modNat) (r:=r) cj ck cr.num ?_
    intro z
    exact ((W (g z)).adjacent (T z)).subset le_rfl
      (Nat.add_le_add_left (i (g z)).isLt _)
  · intro x w hw
    refine ⟨hw.1,fun i j => ?_⟩
    have h := hw.2 (digit i j)
    rw [(digit_split ..).1,(digit_split ..).2] at h
    rw [Nat.add_assoc]
    exact h
  intro x
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end BSV2.RAM.Hankel
