import BSV2.LunaScaleGenericAxes
import BSV2.GenGridVisible
import BSV2.GenLog
import BSV2.GenBranch

/-! Uniform numbering of the extra singleton axes. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
open Tensor.Padding
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m : A → ℕ} {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}

def axisUnitEquiv {g G : ℕ} (J : Fin g → Type) (j : Fin G) (h : ¬j.val < g) :
    Axis J j ≃ PUnit :=
  Equiv.cast (by simp [Axis,h])

theorem axis_card_new {g G : ℕ} {J : Fin g → Type} [∀ i, Fintype (J i)]
    (j : Fin G) (h : ¬j.val < g) : Fintype.card (Axis J j) = 1 := by
  simpa using Fintype.card_congr (axisUnitEquiv J j h)

theorem padded_bound (n : ℕ) : padded n ≤ 2*(n+1) :=
  padded_le (by omega) (by omega : n ≤ n+1)

theorem Calc.padded {X : Type} {Ω : Scope X} {v : X → ℕ}
    (c : Calc Ω v) (s : Short Ω.toFrame v) : Calc Ω (fun x => padded (v x)) := by
  have cc := (Calc.const 2).clog (fun _ => by decide) c s
  have cw : Wide Ω.toFrame (fun x => 1 * 2 ^ Nat.clog 2 (v x)) :=
    (((Calc.const 2).mul (c.add (.const 1))).wide).mono
      (fun x => by simpa only [one_mul] using (show 2 ^ Nat.clog 2 (v x) ≤ 2*(v x+1) from padded_bound (v x)))
  exact ((Calc.const 1).shl cc cw).congr (fun x => one_mul (2 ^ Nat.clog 2 (v x)))

theorem short_padded {X : Type} {Ω : Scope X} {v : X → ℕ}
    (s : Short Ω.toFrame v) : Short Ω.toFrame (fun x => padded (v x)) :=
  (((Bound.const 2).mul (s.add (.const 1))).mono fun x => padded_bound (v x))

noncomputable def padKeys (U : ∀ x, Radix.Letters (I x)) (x : A)
    (j : Fin (padded (m x))) :
    Axis (I x) j ≃ Fin (Fintype.card (Axis (I x) j)) :=
  if h : j.val < m x then
    ((axisEquiv j h).trans (U x ⟨j.val,h⟩)).trans (finCongr (Fintype.card_congr (axisEquiv (I:=I x) j h)).symm)
  else Fintype.equivFin _

theorem padKeys_old (x : A) (j : Fin (padded (m x))) (h : j.val < m x)
    (z : Axis (I x) j) :
    (padKeys U x j z).val = (U x ⟨j.val,h⟩ (axisEquiv j h z)).val := by
  simp only [padKeys,h,↓reduceDIte,Equiv.trans_apply,finCongr_apply,Fin.val_cast]

theorem padKeys_new (x : A) (j : Fin (padded (m x))) (h : ¬j.val < m x)
    (z : Axis (I x) j) : (padKeys U x j z).val = 0 := by
  have hz : (padKeys U x j z).val < 1 :=
    (padKeys U x j z).isLt.trans_eq (axis_card_new j h)
  omega

end BSV2.RAM.Gen

