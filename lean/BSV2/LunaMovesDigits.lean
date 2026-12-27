import BSV2.SparseCountCodes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! The numerical indexing of optional axis lists, with the least significant
    digit at position zero. -/
namespace BSV2.SparseCount
open Finset

def codeIndexEquiv (G b : ℕ) : Code G b ≃ Fin ((G + 1)^b) :=
  (Equiv.piCongrRight fun _ : Fin b => (finSuccEquiv G).symm).trans
    finFunctionFinEquiv

def codeDecode {G b : ℕ} (k : Fin ((G + 1)^b)) : Code G b :=
  (codeIndexEquiv G b).symm k

theorem codeIndex_val {G b : ℕ} (c : Code G b) :
    ((codeIndexEquiv G b c) : ℕ) =
      ∑ j : Fin b, (((finSuccEquiv G).symm (c j)) : ℕ) * (G + 1)^j.val := by
  rfl

theorem codeDecode_digit {G b : ℕ} (k : Fin ((G + 1)^b)) (j : Fin b) :
    codeDecode k j = finSuccEquiv G
      ⟨(k.val / (G + 1)^j.val) % (G + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  rfl

theorem codeDecode_index {G b : ℕ} (c : Code G b) :
    codeDecode (codeIndexEquiv G b c) = c :=
  (codeIndexEquiv G b).left_inv c

theorem codeIndex_decode {G b : ℕ} (k : Fin ((G + 1)^b)) :
    codeIndexEquiv G b (codeDecode k) = k :=
  (codeIndexEquiv G b).right_inv k

theorem codeDecode_none {G b : ℕ} (k : Fin ((G + 1)^b)) (j : Fin b) :
    codeDecode k j = none ↔ (k.val / (G + 1)^j.val) % (G + 1) = 0 := by
  rw [codeDecode_digit, ← finSuccEquiv_zero]
  exact (finSuccEquiv G).injective.eq_iff.trans Fin.ext_iff

theorem codeDecode_some {G b : ℕ} (k : Fin ((G + 1)^b)) (j : Fin b) (i : Fin G) :
    codeDecode k j = some i ↔ (k.val / (G + 1)^j.val) % (G + 1) = i.val + 1 := by
  rw [codeDecode_digit, ← finSuccEquiv_succ i]
  exact (finSuccEquiv G).injective.eq_iff.trans Fin.ext_iff

variable {G : ℕ} {I : Fin G → Type} [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]

theorem successors_sum_index {R : Type} [AddCommMonoid R]
    (P : Layer I) (x : Address I) (b : ℕ) (f : Address I → R) :
    ∑ y ∈ successors P b x, f y =
      ∑ k : Fin ((G + 1)^b), if codeDecode k ∈ choices P b x
        then f (next P x (codeDecode k)) else 0 := by
  rw [successors_sum]
  calc
    ∑ c ∈ choices P b x, f (next P x c) =
        ∑ c : Code G b, if c ∈ choices P b x then f (next P x c) else 0 := by
          rw [← sum_filter]
          simp
    _ = ∑ k : Fin ((G + 1)^b), if codeDecode k ∈ choices P b x
        then f (next P x (codeDecode k)) else 0 :=
          ((codeIndexEquiv G b).symm.sum_comp
            (fun c => if c ∈ choices P b x then f (next P x c) else 0)).symm

end BSV2.SparseCount

