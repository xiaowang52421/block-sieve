import BSV2.AppendixPassCode

/-!
An alternative implementation of the finite symbolic test. It suffices
to run concrete basis vectors up to a fixed finite width. This width is
used only by validation, and it is charged through the arithmetic trace.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K D J : Type} [CommRing K] [Fintype K] [Fintype D] [Fintype J]
  [DecidableEq D] [DecidableEq J] {l d : ℕ}

def cut (q v : ℕ) := v*v*periodCap q

omit [DecidableEq D] in
theorem pattern_short (p : Pattern K D) :
    ∃ d ≤ cut (Fintype.card K) (Fintype.card D), ∃ y z : Columns d D,
      evaluatePattern p = observe K y z := by
  let U := Σ i : D × D, Fin (p i).val
  let e := (Fintype.equivFin U).symm
  refine ⟨Fintype.card U,?_,fun i => (e i).1.1,fun i => (e i).1.2,funext fun A => ?_⟩
  · have h := sum_le_sum (s:=univ)
      (fun i _ => (p i).isLt.le)
    simpa [U,cut,Fintype.card_sigma,Fintype.card_prod] using h
  · rw [observe,power_apply,Equiv.prod_comp e (fun z : U => A z.1.1 z.1.2)]
    rw [Fintype.prod_sigma]
    simp only [prod_const,card_univ,Fintype.card_fin]
    rfl

def impulse (K : Type) [CommRing K] (j : J) (z : Columns d D) : RowsAt K D J d :=
  fun i y => if i=j ∧ y=z then 1 else 0

omit [Fintype K] in
theorem impulse_entry (F : Phase K l) (P : Script K D l J J) (i j : J)
    (y z : Columns d D) :
    P.run F d (impulse K j z) i y = P.coeff F i j (observe K y z) := by
  rw [Script.expansion,sum_eq_single_of_mem j (mem_univ _)]
  · simp only [impulse,mul_ite,mul_one,mul_zero,true_and,Fintype.sum_ite_eq']
  · intro a _ ha
    simp [impulse,ha]

def BasisChecks (F : Phase K l) (P : Script K D l J J) (A : Matrix D D K) :=
  ∀ d < cut (Fintype.card K) (Fintype.card D)+1, ∀ (i j : J) (y z : Columns d D),
    P.run F d (impulse K j z) i y = if j=i then power A d y z else 0

theorem check_equiv (F : Phase K l) (P : Script K D l J J) (A : Matrix D D K) :
    Tests F P A ↔ BasisChecks F P A := by
  constructor
  · intro h d _ i j y z
    rw [impulse_entry]
    classical
    obtain ⟨p,hp⟩ := observed_pattern (K:=K) y z
    rw [hp,h,← hp]
    rfl
  · intro h i j p
    obtain ⟨d,hd,y,z,hp⟩ := pattern_short p
    rw [hp,← impulse_entry]
    exact h d (Nat.lt_succ_of_le hd) i j y z

end BSV2.Appendix.Gen
