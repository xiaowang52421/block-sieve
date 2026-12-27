import BSV2.Grouped

namespace BSV2.Axis
open Finset SparseCount
variable {J E : Type} [Fintype J] [DecidableEq J] [CommRing E] {N : ℕ}

structure Moduli (J : Type) [Fintype J] (N : ℕ) where
  q : J → ℕ
  prime : ∀ j, (q j).Prime
  large : ∀ j, 5 ≤ q j
  different : Function.Injective q
  total : ∏ i, q i = N

namespace Moduli
variable (Q : Moduli J N)

abbrev Index := ∀ i, Fin (Q.q i)

def reduce (x : Fin N) : Q.Index :=
  fun j => ⟨x.val%Q.q j,Nat.mod_lt _ (Q.prime _).pos⟩

omit [DecidableEq J] in
theorem divides (j : J) : Q.q j ∣ N := 
  (dvd_prod_of_mem Q.q (mem_univ j)).trans (dvd_of_eq Q.total)

theorem together {x y : ℕ} (h : ∀ j, x ≡ y [MOD Q.q j]) : x ≡ y [MOD N] := by
  suffices ∀ S : Finset J, x ≡ y [MOD ∏ i ∈ S, Q.q i] by
    simpa [Q.total] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert j S hj ih =>
    have hc : (Q.q j).Coprime (∏ i ∈ S, Q.q i) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro i hi
      apply (Nat.coprime_primes (Q.prime j) (Q.prime i)).mpr
      exact fun he => hj ((Q.different he).symm ▸ hi)
    rw [prod_insert hj]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h j,ih⟩

theorem reduce_inj : Function.Injective Q.reduce := by
  intro x y he
  apply Fin.ext
  exact (Q.together (x:=x.val) (y:=y.val) (fun j =>
    congrArg Fin.val (congrFun he j))).eq_of_lt_of_lt x.isLt y.isLt

noncomputable def crt : Fin N ≃ Q.Index :=
  Equiv.ofBijective Q.reduce ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Q.reduce_inj,by simp [Index,Fintype.card_pi,Q.total]⟩)

def mark (i : J) : Q.Index := fun j =>
  ⟨if i=j then 1 else 0, by have := Q.large j; split <;> omega⟩

noncomputable def idempotent (i : J) := Q.crt.symm (Q.mark i)

theorem residue (i j : J) :
    (Q.idempotent i).val % Q.q j = if i=j then 1 else 0 :=
  congrArg Fin.val (congrFun (Q.crt.apply_symm_apply (Q.mark i)) j)

theorem idempotent_kills (i : J) : N ∣ (Q.idempotent i).val * Q.q i := by
  apply Nat.modEq_zero_iff_dvd.mp
  apply Q.together
  intro j
  unfold Nat.ModEq
  rw [Nat.mul_mod,Q.residue]
  by_cases h : i=j <;> simp [h]

theorem idempotent_keeps {a : ℕ} (i : J) (hp : 0 < a) (ha : a < Q.q i) :
    0 < ((Q.idempotent i).val * a)%N := by
  by_contra! h
  have he := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h)
  have h1 := Nat.mod_eq_zero_of_dvd ((Q.divides i).trans he)
  rw [Nat.mul_mod,Q.residue,ite_eq_left rfl,one_mul,Nat.mod_mod,Nat.mod_eq_of_lt ha] at h1
  omega

theorem crt_product (x y : Fin N) :
    (∑ i, (Q.idempotent i).val * ((Q.crt x i).val * (Q.crt y i).val)) ≡ x.val*y.val [MOD N] := by
  apply Q.together
  intro j
  unfold Nat.ModEq
  rw [Finset.sum_nat_mod]
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · change ((Q.idempotent j).val * (x.val % Q.q j * (y.val % Q.q j))) % Q.q j % Q.q j = _
    rw [Nat.mod_mod,Nat.mul_mod,Q.residue,ite_eq_left rfl,one_mul,Nat.mod_mod,← Nat.mul_mod]
  · intro i _ hij
    rw [Nat.mul_mod,Q.residue,ite_eq_right hij,zero_mul,Nat.zero_mod]

omit [DecidableEq J] in
theorem unit_axis (F : Phase E N) (i : J) : IsUnit (Q.q i:E) := by
  have hu : IsUnit (N:E) := isUnit_iff_exists_inv.mpr ⟨F.inv,(mul_comm ..).trans F.scale⟩
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Q.divides i)) hu

noncomputable def axisPhase (F : Phase E N) (i : J) : Phase E (Q.q i) where
  pos := (Q.prime i).pos
  root := F.root^(Q.idempotent i).val
  periodic := by
    rw [← pow_mul,Short.power_mod F.periodic,Nat.mod_eq_zero_of_dvd (Q.idempotent_kills i),pow_zero]
  sep a hp ha := by
    rw [← pow_mul,Short.power_mod F.periodic]
    exact F.sep _ (Q.idempotent_keeps i hp ha) (Nat.mod_lt _ F.pos)
  inv := ↑((Q.unit_axis F i).unit⁻¹)
  scale := (Q.unit_axis F i).unit.inv_val

theorem decompose (F : Phase E N) (x y : Fin N) :
    (∏ i, (Q.axisPhase F i).forwardMatrix (Q.crt y i) (Q.crt x i)) =
      F.forwardMatrix y x := by
  simp only [Phase.forwardMatrix,Matrix.of_apply,Phase.χ,axisPhase,← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum,Short.power_mod F.periodic,
    (show _ = _ from Q.crt_product y x),← Short.power_mod F.periodic]

end Moduli
end BSV2.Axis

