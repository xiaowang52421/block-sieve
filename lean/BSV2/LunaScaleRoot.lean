import BSV2.GenLog
import BSV2.GenMarksScale

/-! Compute the sparse-count root by a bounded logarithm and test its
power against the available number of rows using capped exponentiation. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A : Type} {Γ : Scope A} {m l β : A → ℕ}

theorem Calc.sparseRoot (cm : Calc Γ m) (cl : Calc Γ l) (cb : Calc Γ β)
    (sm : Short Γ.toFrame m) (sl : Short Γ.toFrame l)
    (hb : ∀ x, 0 < β x) : Calc Γ (fun x => SparseCount.root (m x) (l x) (β x)) := by
  have c : Calc Γ (fun x => SparseCount.mass (m x) (l x)) :=
    ((Calc.const ((4*64)^2)).mul (cm.pow 2)).mul cl
  have s : Short Γ.toFrame (fun x => SparseCount.mass (m x) (l x)) :=
    ((Bound.const ((4*64)^2)).mul (sm.raised 2)).mul sl
  have q : Calc Γ (fun x => Boundary.chunks (SparseCount.mass (m x) (l x)) ((β x)^2)) :=
    (((c.add (cb.pow 2)).sub (.const 1)).quot (cb.pow 2) (fun x => pow_pos (hb x) _))
  have t : Short Γ.toFrame (fun x => Boundary.chunks (SparseCount.mass (m x) (l x))
      ((β x)^2)) := s.mono fun x =>
    (Boundary.chunk_minimal _ _ (pow_pos (hb x) _)).mpr
      (Nat.le_mul_of_pos_right _ (pow_pos (hb x) _))
  exact (Calc.const 2).clog (fun _ => by decide) q t

theorem Detect.sparseRootFits (cm : Calc Γ m) (cl : Calc Γ l) (cb : Calc Γ β)
    (sm : Short Γ.toFrame m) (sl : Short Γ.toFrame l)
    (hb : ∀ x, 0 < β x) :
    Detect Γ (fun x => 2 ^ SparseCount.root (m x) (l x) (β x) ≤ m x) := by
  have cr := cm.sparseRoot cl cb sm sl hb
  have sr : Short Γ.toFrame (fun x => SparseCount.root (m x) (l x) (β x)) := by
    have s : Short Γ.toFrame (fun x => SparseCount.mass (m x) (l x)) :=
      ((Bound.const ((4*64)^2)).mul (sm.raised 2)).mul sl
    apply s.mono
    intro x
    have h := (SparseCount.root_minimal (m x) (l x) (hb x) _).mpr
      (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (pow_pos (hb x) _)))
    exact h
  have cp := (Calc.const 2).cap (fun _ => by decide) cr sr (cm.add (.const 1))
  apply (cp.less (cm.add (.const 1))).congr
  intro x
  simp only [min_lt_iff,lt_self_iff_false,or_false,Nat.lt_succ_iff]

end BSV2.RAM.Gen
