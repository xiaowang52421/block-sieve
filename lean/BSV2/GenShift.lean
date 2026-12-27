import BSV2.GenCoord

/-! Reduction after one multiplication by the distinguished root.
Only a shift and one scalar multiple of the modulus are needed. -/
namespace BSV2.RAM.Gen.coord
open Polynomial AdjoinRoot
variable {R : Type} [CommRing R] [Nontrivial R] {Q : R[X]}

theorem shift (h : Q.Monic) (hd : 0<Q.natDegree) (v : AdjoinRoot Q) (i : ℕ) :
    coord h (v * root Q) i =
      (if i=0 then 0 else coord h v (i-1)) - coord h v (Q.natDegree-1)*Q.coeff i := by
  let P := modByMonicHom h v
  let Z := P*X - C (P.coeff (Q.natDegree-1))*Q
  have he : mk Q Z = v * root Q := by
    rw [show Z = P*X - C (P.coeff (Q.natDegree-1))*Q from rfl,
      map_sub,map_mul,map_mul,mk_X,mk_leftInverse h v,
      show mk Q Q = 0 from mk_eq_zero.mpr (dvd_refl _),mul_zero,sub_zero]
  have hp : P.degree < (Q.natDegree : WithBot ℕ) :=
    (small h v).trans_le degree_le_natDegree
  have hz : Z.degree < Q.degree := by
    rw [degree_eq_natDegree h.ne_zero,degree_lt_iff_coeff_zero]
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hd.trans_le hj).ne'
    rw [show Z = P*X - C (P.coeff (Q.natDegree-1))*Q from rfl,
      coeff_sub,coeff_mul_X,coeff_C_mul]
    rcases hj.eq_or_lt with hq|hq
    · rw [← hq,h.coeff_natDegree,mul_one,show Q.natDegree-1=k by omega,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt hq,mul_zero,sub_zero]
      exact (degree_lt_iff_coeff_zero P _).mp hp k (by omega)
  rw [← he,coord,modByMonicHom_mk,(modByMonic_eq_self_iff h).mpr hz]
  change (P*X - C (P.coeff (Q.natDegree-1))*Q).coeff i = _
  rw [coeff_sub,coeff_C_mul]
  cases i with
  | zero => rw [coeff_mul_X_zero,ite_eq_left rfl]; rfl
  | succ j => rw [coeff_mul_X,ite_eq_right (Nat.succ_ne_zero _)]; rfl

end BSV2.RAM.Gen.coord
