import BSV2.AppendixSynthesis
import BSV2.Unpair

/-! The two ring cases need exactly 216 and 168 leaves on the paired
alphabet. All leaf counts include the scalar normalizations. -/
namespace BSV2.Appendix.Gen.Realizes
open Kernel Matrix
variable {R : Type} [CommRing R] {l a : ℕ} [NeZero l] {F : Phase R l}

theorem binary (F : Phase R 2) (hr : F.root = -1) :
    Realizes F 54 (elementary (0:Fin 3) 1 (1:R)) := by
  have hp := (forward F).pad
  have hq := (backward F).pad
  have he := scale_cost F (1:Fin 3) (-1:R)
  have hl : Realizes F 4 (left2 F) :=
    ((hp.reindex _ _).mul (he.mul (hp.reindex _ _))).mul (hp.reindex _ _)
  have ht : Realizes F 7 (right2 F) :=
    ((hq.reindex _ _).mul ((hq.reindex _ _).mul he)).mul (hq.reindex _ _)
  obtain ⟨hz,hj,hn⟩ := pivot2 F hr
  have hs := F.scale
  norm_num only [Nat.cast_ofNat] at hs
  have ha : IsUnit (2:R) := isUnit_of_mul_isUnit_right
    (show IsUnit (F.inv*2) by rw [hs];exact isUnit_one)
  have hu : IsUnit (F.inv) := isUnit_of_mul_isUnit_left
    (show IsUnit (F.inv*2) by rw [hs];exact isUnit_one)
  exact relocate (synthesize hl ht (pair2 F) (show (2:Fin 3) ≠ 0 by decide) hz
    (by rw [hj];exact isUnit_one) (by rw [hn];exact hu.pow _) ha
    (by rw [show (2:R)-1=1 by ring];exact isUnit_one)) (by decide) (by decide)

theorem ternary (hloc : Sync.Local R) (G : Phase R 9) (F : Phase R 3) :
    Realizes F 42 (elementary (0:Fin 3) 1 (1:R)) := by
  have he (a b : R) : Realizes F 4 (turn F a b) :=
    ((backward F).mul (diag F _)).mul (forward F)
  obtain ⟨ht,ha,hu,h₃⟩ := nine_units G
  obtain ⟨v,hv⟩ := ht.exists_right_inv
  obtain ⟨z,hz⟩ := hu.exists_right_inv
  have hm := turn_pair F hv hz
  have h0 : turn F G.root (-(1+G.root)) 0 0 = 0 := by rw [turn_pivot,add_neg_cancel,mul_zero]
  obtain ⟨j,hj,hj'⟩ := unit_column hloc hm h0
  exact relocate (synthesize (he _ _) (he _ _) hm hj h0 hj' (turn_unit F hv hz h₃)
    ht ha) hj (by decide)

theorem pair_of_three (h : Realizes F a (elementary (0:Fin 3) 1 (1:R)))
    (j i : Twin) (hne : j ≠ i) : Realizes F a (elementary j i (1:R)) := by
  let e : Twin ≃ Option (Fin 3) := Fintype.equivOfCardEq (by simp [Twin])
  have he : e j ≠ e i := e.injective.ne hne
  have hg := relocate (add_wire h) (by decide) he
  exact rename_shear hg e rfl rfl

theorem twinned (h : Realizes F a (elementary (0:Fin 3) 1 (1:R))) :
    Realizes F (a+a+(a+a)) (cartesian (U R) (U R)) := by
  have hx : Realizes F (a+a) (cartesian (U R) (1 : Matrix (Fin 2) (Fin 2) R)) := by
    rw [first_wire]
    exact (pair_of_three h _ _ (by decide)).mul (pair_of_three h _ _ (by decide))
  have hy : Realizes F (a+a) (cartesian (1 : Matrix (Fin 2) (Fin 2) R) (U R)) := by
    have he : cartesian (1 : Matrix (Fin 2) (Fin 2) R) (U R) =
        (cartesian (U R) (1 : Matrix (Fin 2) (Fin 2) R)).submatrix
          (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
      ext i j
      exact mul_comm _ _
    rw [he]
    exact hx.reindex _ _
  have he := hx.mul hy
  rwa [cartesian_mul,mul_one,one_mul] at he

theorem binary_recipe (F : Phase R 2) (hr : F.root = -1) :
    Realizes F 216 (cartesian (U R) (U R)) := twinned (binary F hr)

theorem ternary_recipe (hloc : Sync.Local R) (G : Phase R 9) (F : Phase R 3) :
    Realizes F 168 (cartesian (U R) (U R)) := twinned (ternary hloc G F)

end BSV2.Appendix.Gen.Realizes
