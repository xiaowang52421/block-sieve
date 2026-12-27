import BSV2.Pairs

namespace BSV2.Tensor
open SparseCount Finset
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
  {G e : ℕ} {I : Fin G → Type} (P : Pairs I) (z : Tags P)

def free := (univ : Finset (Fin G)).filter (fun i => (P i).dim (z i) = 1)

theorem free_card : (free P z).card = dim P z := by
  unfold free dim
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  have := (P i).dim_le (z i)
  split <;> omega

theorem free_iff {i : Fin G} : i ∈ free P z ↔ (P i).dim (z i) = 1 := by simp [free]

noncomputable def names : ↥(free P z) ≃ Fin (dim P z) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,free_card])

def bitVal (x : Bits P z) (i : Fin G) : Fin 2 :=
  ⟨(x i).val,(x i).isLt.trans_le (by
     simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) ((P i).dim_le (z i)))⟩

noncomputable def coordinates (x : Bits P z) (j : Fin (dim P z)) :=
  bitVal P z x ((names P z).symm j).val

theorem inactive (x : Bits P z) {i : Fin G} (hi : i ∉ free P z) : (x i).val = 0 := by
  rw [free_iff] at hi
  have hd := (P i).dim_le (z i)
  have he : 2^((P i).dim (z i))=1 := by rw [show (P i).dim (z i)=0 by omega,pow_zero]
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((x i).isLt.trans_eq he))

theorem coord_order (x y : Bits P z) :
    (∀ i, y i ≤ x i) ↔ (∀ j, coordinates P z y j ≤ coordinates P z x j) := by
  constructor
  · intro h j; exact h ((names P z).symm j).val
  · intro h i
    by_cases hi : i ∈ free P z
    · have hh := h (names P z ⟨i,hi⟩)
      rw [coordinates,coordinates,Equiv.symm_apply_apply] at hh
      exact hh
    · rw [Fin.le_def,inactive P z x hi,inactive P z y hi]

theorem coord_inj : Function.Injective (coordinates P z) := by
  intro x y he
  have h1 := (coord_order P z x y).mpr (fun i => le_of_eq (congrFun he.symm i))
  have h2 := (coord_order P z y x).mpr (fun i => le_of_eq (congrFun he i))
  exact funext (fun i => le_antisymm (h2 i) (h1 i))

noncomputable def cubeEquiv : Bits P z ≃ BoolGrid (dim P z) :=
  Equiv.ofBijective (coordinates P z)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨coord_inj P z,by rw [cube_card]; simp [BoolGrid]⟩)

theorem pair_decoded (t : Tags P) (y : Bits P z) (x : Bits P t) (i : Fin G) :
    pairEntry (P i) (decode P z y i) (decode P t x i) ↔
      z i = t i ∧ (y i).val ≤ (x i).val := by
  change pairEntry (P i) ((P i).split.symm ⟨z i,y i⟩) ((P i).split.symm ⟨t i,x i⟩) ↔ _
  simp only [pairEntry,Equiv.apply_symm_apply,digit_mk]

theorem cube_other {t : Tags P} (h : t ≠ z) (y : Bits P z) (x : Bits P t) :
    product (pairFamily (E:=E) P) (decode P z y) (decode P t x) = 0 := by
  by_contra hh
  apply h
  funext i
  have h₁ := component_live _ _ _ hh i
  have he : pairEntry (P i) (decode P z y i) (decode P t x i) :=
    Classical.byContradiction fun hn => h₁ (ite_eq_right hn)
  exact ((pair_decoded P z t y x i).mp he).1.symm

theorem cube_same (y x : Bits P z) :
    product (pairFamily (E:=E) P) (decode P z y) (decode P z x) =
    if ∀ i, y i ≤ x i then 1 else 0 := by
  simp only [product_apply,pairFamily,pairOp,Matrix.of_apply,pair_decoded, true_and,
    Fintype.prod_ite_zero,prod_const_one,Fin.le_def]

section Finite
variable [∀ i, Fintype (I i)]

theorem cube_action (v : Address I → E) (y : Bits P z) :
    (product (pairFamily P)).mulVec v (decode P z y) =
      ∑ x : Bits P z, if ∀ i, y i ≤ x i then v (decode P z x) else 0 := by
  rw [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp (cubes P).symm,Fintype.sum_sigma]
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · apply sum_congr rfl
    intro x _
    change product (pairFamily P) (decode P z y) (decode P z x) * _ = _
    rw [cube_same,ite_mul,one_mul,zero_mul]
    rfl
  · intro t _ ht
    apply sum_eq_zero
    intro x _
    change product (pairFamily P) (decode P z y) (decode P t x) * _ = _
    rw [cube_other P z ht,zero_mul]

theorem cube_expanded (B : PowerVec R E e) (v : Coding.Cell I e → R) (y : Bits P z) (j : Fin e) :
    (B.expandMatrix (product (pairFamily P))).mulVec v (decode P z y,j) =
      ∑ x : Bits P z, if ∀ i, y i ≤ x i then v (decode P z x,j) else 0 := by
  rw [PowerVec.expanded_action,PowerVec.pack]
  dsimp only
  rw [cube_action,PowerVec.encode_sum]
  refine sum_congr rfl fun x _ => ?_
  split
  · exact congrFun (B.pack_unpack v) (decode P z x,j)
  · simp [PowerVec.encode]

end Finite

end BSV2.Tensor

