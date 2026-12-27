import BSV2.Copies

/-! Operate one prime direction at a time inside a group of bounded size,
using parallel banks of borrowed fibres. -/
namespace BSV2.Sync
open SparseCount Matrix Finset
variable {E J : Type} [CommRing E] [Fintype J] [DecidableEq J]
variable {I : J → Type} [∀ i,Fintype (I i)] [∀ i,DecidableEq (I i)]
variable {d : ℕ}

abbrev Axial (I : J → Type) (E : Type) := ∀ i, Matrix (I i) (I i) E

def axisProduct (M : Axial I E) (S : Finset J) : Matrix (Address I) (Address I) E :=
  Matrix.of fun y x => ∏ i, (if i ∈ S then M i else 1) (y i) (x i)

omit [∀ i,Fintype (I i)] in
theorem axis_none (M : Axial I E) : axisProduct M ∅ = 1 := by
  ext y x
  simp only [axisProduct,Matrix.of_apply,notMem_empty,ite_false,Matrix.one_apply,
    Fintype.prod_ite_zero,prod_const_one,funext_iff]

omit [∀ i,Fintype (I i)] in
theorem axis_all (M : Axial I E) (y x : Address I) :
    axisProduct M univ y x = ∏ i, M i (y i) (x i) := by simp [axisProduct]

theorem insert_axis (M : Axial I E) {S : Finset J} {i : J} (hi : i ∉ S) :
    axisProduct M (insert i S) = axisProduct M {i} * axisProduct M S := by
  ext y x
  let a (j : J) := if j ∈ ({i}:Finset J) then M j else 1
  let b (j : J) := if j ∈ S then M j else 1
  have he (j : J) : (if j ∈ insert i S then M j else 1) = a j * b j := by
    by_cases h : j=i
    · subst j; simp [a,b,hi]
    · simp [a,b,h]
  simp only [axisProduct,Matrix.of_apply,Matrix.mul_apply]
  simp_rw [he,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

abbrev Except (I : J → Type) (i : J) := (j : {j : J // j≠i}) → I j.val

def peelAxis (I : J → Type) (i : J) : Address I ≃ (Except I i × I i) :=
  (Equiv.piSplitAt i I).trans (Equiv.prodComm _ _)

omit [∀ i,Fintype (I i)] in
theorem one_axis (M : Axial I E) (i : J) (x y : Address I) :
    axisProduct M {i} y x =
      if (peelAxis I i y).1=(peelAxis I i x).1 then M i (y i) (x i) else 0 := by
  rw [axisProduct,Matrix.of_apply,← mul_prod_erase univ _ (mem_univ i)]
  simp only [mem_singleton,ite_true]
  have heq (j) (hj : j ∈ univ.erase i) :
      (if j=i then M j else 1) (y j) (x j) = if y j=x j then 1 else 0 := by
    rw [ite_eq_right (mem_erase.mp hj).1,Matrix.one_apply]
  rw [prod_congr rfl heq,prod_boole,mul_ite,mul_one,mul_zero]
  have hh : (∀ j ∈ univ.erase i, y j=x j) ↔
      (peelAxis I i y).1=(peelAxis I i x).1 := by
    refine ⟨fun h => funext fun j => h j.val (mem_erase.mpr ⟨j.property,mem_univ _⟩),
      fun h j hj => ?_⟩
    exact congrFun h ⟨j,(mem_erase.mp hj).1⟩
  simp only [hh]

theorem axis_fibres (M : Axial I E) (i : J) :
    (axisProduct M {i}).mulVec = along (peelAxis I i).symm (copies (M i).mulVec) := by
  funext x y
  rw [Matrix.mulVec,dotProduct,← Equiv.sum_comp (peelAxis I i).symm,Fintype.sum_prod_type]
  let z := (peelAxis I i y).1
  rw [sum_eq_single_of_mem z (mem_univ z)]
  · apply sum_congr rfl
    intro t _
    rw [one_axis,Equiv.apply_symm_apply,ite_eq_left (show (peelAxis I i y).1 = z from rfl)]
    have he : ((peelAxis I i).symm (z,t)) i=t := by
      exact congrArg Prod.snd ((peelAxis I i).apply_symm_apply (z,t))
    rw [he]
    rfl
  · intro v _ hv
    apply sum_eq_zero
    intro t _
    rw [one_axis,Equiv.apply_symm_apply,ite_eq_right (Ne.symm hv),zero_mul]

omit [∀ i,DecidableEq (I i)] in
theorem enough_fibres (h : ∀ i, 4 ≤ Fintype.card (I i)) (hj : 3 ≤ Fintype.card J) (i : J) :
    16 ≤ Fintype.card (Except I i) := by
  have hcard : 2 ≤ Fintype.card {j : J // j≠i} := by
    rw [Fintype.card_subtype]
    have hs : univ.filter (fun j : J => j≠i) = univ.erase i := by ext;simp
    rw [hs,card_erase_of_mem (mem_univ _),card_univ]
    omega
  rw [Fintype.card_pi]
  calc
    _ = 4^2 := by decide
    _ ≤ 4^(Fintype.card {j : J // j≠i}) := Nat.pow_le_pow_right (by decide) hcard
    _ = ∏ _j : {j : J // j≠i}, 4 := by rw [prod_const,card_univ]
    _ ≤ _ := prod_le_prod (fun j _ => h j.val)

theorem parallel_group (M : Axial I E)
    (hw : ∀ i, Space d (16*Fintype.card (I i)) (M i).mulVec)
    (h : ∀ i, 4 ≤ Fintype.card (I i)) (hj : 3 ≤ Fintype.card J) (S : Finset J) :
    Depth (S.card*(31*d)) (axisProduct M S).mulVec := by
  induction S using Finset.induction_on with
  | empty =>
    rw [axis_none]
    exact (Depth.idle _).congr (fun x i => congrFun (one_mulVec x).symm i)
  | @insert i S hi ih =>
    have hx := (all_copies (hw i) (enough_fibres h hj i)).transport (peelAxis I i).symm
    rw [← axis_fibres] at hx
    rw [insert_axis M hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact (ih.seq hx).congr (fun v i => congrFun (Matrix.mulVec_mulVec v _ _) i)

end BSV2.Sync

