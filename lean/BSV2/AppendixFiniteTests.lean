import BSV2.AppendixSymbolic

/-!
A decidable, sound and complete finite test for a specification quantified
over all tensor lengths. The bound on multiplicities is independent of
the script and of the number of recursively generated calls.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K X J : Type} [CommRing K] [Fintype X] [DecidableEq X] [Fintype J]
  [DecidableEq J] {l f : ℕ}

def Implements (F : Phase K l) (P : Script K X l J J) (D : Matrix X X K) :=
  ∀ f, P.run F f = fun x j => (power D f).mulVec (x j)

theorem script_entry {F : Phase K l} {P : Script K X l J J} {D : Matrix X X K}
    (h : Implements F P D) (i j : J) (y z : Columns f X) :
    P.coeff F i j (observe K y z) = if j=i then observe K y z D else 0 := by
  let x := fun (a : J) (b : Columns f X) => if a=j ∧ b=z then (1:K) else 0
  have he := P.expansion F x i y
  rw [h,sum_eq_single_of_mem j (mem_univ _)] at he
  · simp only [x,Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero,true_and,
      Fintype.sum_ite_eq'] at he
    rw [← he]
    by_cases e : j=i
    · subst j; simp [observe]
    · simp [e,Ne.symm e]
  · intro a _ ha
    simp [x,ha]

variable [Fintype K] [DecidableEq K]

def Tests (F : Phase K l) (P : Script K X l J J) (D : Matrix X X K) :=
  ∀ (i j : J) (p : Pattern K X),
    P.coeff F i j (evaluatePattern p) = if j=i then evaluatePattern p D else 0

instance (F : Phase K l) (P : Script K X l J J) (D : Matrix X X K) :
    Decidable (Tests F P D) := by unfold Tests;infer_instance

omit [DecidableEq K] in
theorem test_complete {F : Phase K l} {P : Script K X l J J} {D : Matrix X X K}
    (h : Implements F P D) : Tests F P D := by
  intro i j p
  obtain ⟨f,y,z,he⟩ := pattern_realized p
  rw [he]
  exact script_entry h i j y z

theorem test_sound {F : Phase K l} {P : Script K X l J J} {D : Matrix X X K}
    (h : Tests F P D) : Implements F P D := by
  intro f
  funext x i y
  rw [Script.expansion,sum_eq_single_of_mem i (mem_univ _)]
  · refine sum_congr rfl fun z _ => ?_
    obtain ⟨p,hp⟩ := observed_pattern (K:=K) y z
    rw [hp,h,ite_eq_left (rfl : i=i),← hp]
    rfl
  · intro j _ hj
    refine sum_eq_zero fun z _ => ?_
    obtain ⟨p,hp⟩ := observed_pattern (K:=K) y z
    rw [hp,h,ite_eq_right hj,zero_mul]

theorem finite_test (F : Phase K l) (P : Script K X l J J) (D : Matrix X X K) :
    Tests F P D ↔ Implements F P D := ⟨test_sound,test_complete⟩

end BSV2.Appendix.Gen
