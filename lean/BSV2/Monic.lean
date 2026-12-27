import BSV2.Series

/-! Division with remainder by a fixed monic polynomial over a commutative ring.
The recurrence for the inverse has no non-unit division. -/
namespace BSV2.Poly
open Polynomial Finset
variable {R : Type} [CommRing R] {u d k : ℕ} {F A : R[X]}

noncomputable def reciprocal (F : R[X]) : PowerSeries R :=
  PowerSeries.invOfUnit (F.reverse : PowerSeries R) 1

theorem reciprocal_constant (hF : F.Monic) :
    PowerSeries.constantCoeff (F.reverse:PowerSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,coeff_reverse,
    Polynomial.revAt_le (Nat.zero_le _),Nat.sub_zero,hF.coeff_natDegree]

theorem reciprocal_inverse (hF : F.Monic) :
    reciprocal F * (F.reverse:PowerSeries R) = 1 :=
  PowerSeries.invOfUnit_mul _ _ (reciprocal_constant hF)

theorem reciprocal_rule (F : R[X]) (n : ℕ) :
    PowerSeries.coeff n (reciprocal F) =
      if n=0 then 1 else
      -(∑ i ∈ range (n+1), if n-i < n then
        F.reverse.coeff i * PowerSeries.coeff (n-i) (reciprocal F) else 0) := by
  rw [reciprocal,PowerSeries.coeff_invOfUnit,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [inv_one,Units.val_one,neg_mul,one_mul,Polynomial.coeff_coe]

theorem reverse_low (hF : F.Monic) (hp : 0 < F.natDegree) (hD : F.natDegree < u)
    (hA : A.natDegree < u) (i : ℕ) (hi : i < u-F.natDegree) :
    PowerSeries.coeff i (reflect (u-1) A : PowerSeries R) =
    PowerSeries.coeff i ((F.reverse:PowerSeries R) *
      (reflect (u-1-F.natDegree) (A /ₘ F) : PowerSeries R)) := by
  have hne : F ≠ 1 := by
    intro he; rw [he,natDegree_one] at hp;omega
  have hq : (A /ₘ F).natDegree ≤ u-1-F.natDegree := by
    rw [natDegree_divByMonic _ hF]
    omega
  have hmul := reflect_mul F (A /ₘ F) (le_refl F.natDegree) hq
  rw [Nat.add_sub_of_le (by omega)] at hmul
  have hr := natDegree_modByMonic_lt A hF hne
  have he : A %ₘ F + F * (A /ₘ F) = A := modByMonic_add_div _ _
  rw [← Polynomial.coe_mul,Polynomial.coeff_coe,Polynomial.coeff_coe, reverse,← hmul]
  calc
    _ = (reflect (u-1) (A %ₘ F + F * (A /ₘ F))).coeff i := by rw [he]
    _ = _ := by
      rw [reflect_add,coeff_add,coeff_reflect,revAt_le (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega : (A %ₘ F).natDegree < u-1-i),zero_add]

theorem quotient_rule (hF : F.Monic) (hp : 0 < F.natDegree) (hD : F.natDegree < u)
    (hA : A.natDegree < u) (i : ℕ) (hi : i < u-F.natDegree) :
    PowerSeries.coeff i (reciprocal F * (reflect (u-1) A : PowerSeries R)) =
      (A /ₘ F).coeff (u-1-F.natDegree-i) := by
  rw [low_depends _ _ _ (reverse_low hF hp hD hA) i hi,
    ← mul_assoc,reciprocal_inverse hF,one_mul,Polynomial.coeff_coe,coeff_reflect,
    Polynomial.revAt_le (by omega)]

noncomputable def quotient (F : R[X]) (x : Fin u → R) := vector u (polynomial x /ₘ F)
noncomputable def remainder (F : R[X]) (x : Fin u → R) := vector u (polynomial x %ₘ F)

noncomputable def reversePlace (F : R[X]) (i : Fin u) : Option (Fin (2*u)) :=
  if _h : i.val < u-F.natDegree then some ⟨u-1-F.natDegree-i.val, by omega⟩ else none

def reversed (x : Fin u → R) (i : Fin u) := x ⟨u-1-i.val,by omega⟩

theorem reverse_coeff (x : Fin u → R) :
    part u ((reflect (u-1) (polynomial x)):PowerSeries R) = reversed x := by
  funext i
  rw [part,Polynomial.coeff_coe,coeff_reflect,revAt_le (by omega),poly_coeff,
    coefficient_lt _ (by omega)]
  rfl

theorem quotient_vector (hF : F.Monic) (hp : 0 < F.natDegree) (hD : F.natDegree < u)
    (x : Fin u → R) :
    quotient F x =
      wires (reversePlace F) (linearProduct u (part u (reciprocal F)) (reversed x)) := by
  have hA := poly_natural x (by omega)
  funext i
  unfold quotient vector wires reversePlace
  split
  next hi =>
    have he := quotient_rule hF hp hD hA (u-1-F.natDegree-i.val) (by omega)
    rw [show u-1-F.natDegree-(u-1-F.natDegree-i.val) = i.val by omega] at he
    have hj : u-1-F.natDegree-i.val < u := by omega
    have he' := series_low (reciprocal F)
      (reflect (u-1) (polynomial x):PowerSeries R) (⟨_,hj⟩ : Fin u)
    rw [reverse_coeff] at he'
    exact he.symm.trans he'
  next hi =>
    rw [read_zero]
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_divByMonic _ hF]
    omega

theorem remainder_vector (F : R[X]) (x : Fin u → R) (i : Fin u) :
    remainder F x i = x i - linearProduct u (vector u F) (quotient F x) ⟨i.val,by omega⟩ := by
  rw [remainder,vector,modByMonic_eq_sub_mul_div,coeff_sub,poly_coeff,
    coefficient_lt x i.isLt, multiply_low _ _ i]
  rfl

theorem quotient_cost (hF : F.Monic) (hp : 0 < F.natDegree) (hD : F.natDegree < u)
    (hg : Bilinear (R:=R) (linearProduct u) k) : Feasible (quotient (u:=u) F) k := by
  have h := (hg.fix_left (part u (reciprocal F))).input
    (fun i : Fin u => (⟨u-1-i.val,by omega⟩ : Fin u))
  apply ((h.seq (Feasible.copy (reversePlace (u:=u) F))).mono (Nat.add_zero k).le).congr
  exact fun x => congrFun (quotient_vector hF hp hD x).symm

theorem remainder_cost (hF : F.Monic) (hp : 0 < F.natDegree) (hD : F.natDegree < u)
    (hg : Bilinear (R:=R) (linearProduct u) k) :
    Feasible (remainder (u:=u) F) (2*k+u) := by
  have hc := ((quotient_cost hF hp hD hg).seq (hg.fix_left (vector u F))).post
    (fun i : Fin u => (⟨i.val,by omega⟩ : Fin (2*u)))
  have he := (Feasible.permute (R:=R) (id : Fin u → Fin u)).combine hc
    (fun _ => 1) (fun _ => -1)
  refine (he.mono (by rw [Fintype.card_fin];omega)).congr ?_
  intro x i
  simp only [id_eq,one_mul,neg_mul,← sub_eq_add_neg]
  exact (remainder_vector F x i).symm

end BSV2.Poly

