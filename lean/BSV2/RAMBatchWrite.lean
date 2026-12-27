import BSV2.RAMWorkMatrix
import BSV2.AppendixScaleGroups

/-! Write a packed batch in group, site, coordinate order. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
open Appendix.Product.Machine.Scale (Groups)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a z k N M U : X → ℕ}

abbrev Rows (b L k N U : ℕ) := Fin k → Fin N × Fin U → V b L

def PackedRows {L k N U : ℕ} (w : Mem) (a : ℕ) (D : Rows b L k N U) :=
  ∀ (i : Fin k) (j : Fin N) (l : Fin U),
    Rep (D i (j,l)) (w (a+i.val*(N*U)+j.val*U+l.val))

variable {D : ∀ x, Rows b (L x) (k x) (N x) (U x)}

theorem Work.rows (ha : Frozen Γ a) (hk : Quick Γ k) (hN : Frozen Γ N) (hU : Frozen Γ U)
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : ∀ y, Fin (k (f y))⦄ ⦃j : ∀ y, Fin (N (f y))⦄ ⦃l : ∀ y, Fin (U (f y))⦄,
      Quick Δ (fun y => (i y).val) → Quick Δ (fun y => (j y).val) →
      Quick Δ (fun y => (l y).val) →
      (∀ y, Keeps (a (f y)) (k (f y)*(N (f y)*U (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      PackedQuery Δ (fun y => D (f y) (i y) (j y,l y))) :
    Work Γ (fun x => k x*(N x*U x)) (fun x w =>
      Keeps (a x) (k x*(N x*U x)) (Γ.mem x) w ∧ PackedRows w (a x) (D x)) := by
  refine (Work.matrix (V:=fun x i j => D x i (j.divNat,j.modNat)) ha hk
    (hN.mul hU) ?_).post ?_
  · intro Y Δ f p i j ci cj H
    obtain ⟨u,v⟩ := cj.splitDigit (i:=j) (hU p)
    exact h p ci u v H
  intro x w hw
  refine ⟨hw.1,fun i j l => ?_⟩
  have q := hw.2 i (digit j l)
  rw [(digit_split j l).1,(digit_split j l).2] at q
  simpa only [digit, Nat.add_assoc] using q

end BSV2.RAM
