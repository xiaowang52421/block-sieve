import BSV2.RAMHankelPlan

/-! Fill the native rectangular format used by the polynomial machine. The current row index is also paid for. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

variable {L M Q U a d src dst tmp cut : X → ℕ} {P : X → Plan b}
variable [NeZero b] {A : ∀ x, Data b (L x) (Q x) (U x)}

theorem write (ha : Frozen Γ a) (hq : Quick Γ Q) (hu : Frozen Γ U)
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : ∀ y, Fin (Q (f y))⦄ ⦃j : ∀ y, Fin (U (f y))⦄,
      Quick Δ (fun y => (i y).val) → Quick Δ (fun y => (j y).val) →
      (∀ y, Keeps (a (f y)) (Q (f y)*U (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      PackedQuery Δ (fun y => A (f y) (i y) (j y))) :
    Work Γ (fun x => Q x*U x) (fun x w =>
      Keeps (a x) (Q x*U x) (Γ.mem x) w ∧ Vectors w (a x) (A x)) := by
  refine (Work.matrix (V:=A) ha hq hu h).post ?_
  intro x w hw
  exact ⟨hw.1,fun i j => by rw [Nat.add_assoc]; exact hw.2 i j⟩

theorem read {i : ∀ x, Fin (Q x)} {j : ∀ x, Fin (U x)}
    (ha : Quick Γ a) (hu : Quick Γ U) (hs : Wide Γ (fun x => 2^(b*L x)))
    (ci : Quick Γ (fun x => (i x).val)) (cj : Quick Γ (fun x => (j x).val))
    (h : ∀ x, Vectors (Γ.mem x) (a x) (A x)) :
    PackedQuery Γ (fun x => A x (i x) (j x)) :=
  PackedQuery.read ((ha.add (ci.mul hu)).add cj) hs fun x => h x _ _

end BSV2.RAM.Hankel
