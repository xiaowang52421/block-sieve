import BSV2.GenGroupCRT

/-! Initial sections of any finite numbering and scalar products
on these sections. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}

namespace Book
variable (D : Book Γ I)

omit [∀ x, DecidableEq (I x)] in
def beforeKey (x : A) (j : ℕ) := univ.filter fun i => D.num x i < j

def nextKey (u : Request D.size) := (D.key u.1).symm u.2

omit [∀ x, DecidableEq (I x)] in
theorem before_zero (x : A) : D.beforeKey x 0 = ∅ := by
  simp [beforeKey]

omit [∀ x, DecidableEq (I x)] in
theorem before_all (x : A) : D.beforeKey x (D.size x) = univ := by
  ext i
  simp [beforeKey,D.num_lt]

omit [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] in
theorem next_num (x : A) (j : Fin (D.size x)) :
    D.num x (D.nextKey ⟨x,j⟩) = j.val :=
  congrArg Fin.val (Equiv.apply_symm_apply ..)

theorem before_insert (x : A) (j : Fin (D.size x)) :
    D.beforeKey x (j.val+1) = insert (D.nextKey ⟨x,j⟩) (D.beforeKey x j.val) ∧
      D.nextKey ⟨x,j⟩ ∉ D.beforeKey x j.val := by
  constructor
  · ext i
    simp only [beforeKey,mem_filter,mem_univ,true_and,mem_insert]
    rw [← (D.num_inj x).eq_iff,D.next_num]
    omega
  simp [beforeKey,D.next_num]

omit [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] in
theorem next_calc :
    (D.scope (Request.into Γ D.size)).Known D.nextKey :=
  (Request.index D.count.wide).congr fun ⟨x,j⟩ => (D.next_num x j).symm

end Book

end BSV2.RAM.Gen
