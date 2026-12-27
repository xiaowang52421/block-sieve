import BSV2.GenCodeDivision

/-! The stopping index records all factors with multiplicity, including the empty list at order one. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]

variable {a i : ℕ}

theorem residue_tail (ha : 0<a) (i : ℕ) : residueAfter a i ≤ max 1 (a-i) := by
  induction i with
  | zero => exact le_max_right ..
  | succ i ih =>
    have h := (residue_bounds ha i).1
    rw [residueAfter]
    by_cases e : residueAfter a i=1
    · simp [e]
    have hlt := Nat.div_lt_self h (Nat.minFac_prime e).one_lt
    change residueAfter a i / (residueAfter a i).minFac ≤ _
    omega

noncomputable def stopAt (a : ℕ) := locate a (fun i => residueAfter a i=1)

theorem residue_end (ha : 0<a) : residueAfter a (stopAt a)=1 := by
  rcases (locate_bound a (fun i => residueAfter a i=1)).eq_or_lt with h|h
  · rw [stopAt,h]
    have := residue_tail ha a
    have := (residue_bounds ha a).1
    omega
  exact locate_lt h

def primesTaken (a i : ℕ) :=
  (List.range i).map fun j => (residueAfter a j).minFac

theorem taken_product (a i : ℕ) :
    (primesTaken a i).prod * residueAfter a i = a := by
  induction i with
  | zero => simp [primesTaken,residueAfter]
  | succ i ih =>
    unfold primesTaken at *
    rw [List.range_succ,List.map_append,List.prod_append,List.map_singleton,
      List.prod_singleton,residueAfter,mul_assoc]
    exact (congrArg (fun x => _*x) (Nat.mul_div_cancel' (Nat.minFac_dvd (residueAfter a i)))).trans ih

noncomputable def primeChain (a : ℕ) := primesTaken a (stopAt a)

theorem chain_product (ha : 0<a) : (primeChain a).prod=a := by
  have h := taken_product a (stopAt a)
  rw [residue_end ha,mul_one] at h
  exact h

theorem chain_prime (ha : 0<a) (h : i ∈ primeChain a) : i.Prime ∧ i≤a := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have lt := List.mem_range.mp hj
  have hb := residue_bounds ha j
  refine ⟨Nat.minFac_prime (fun he => ?_),(Nat.minFac_le hb.1).trans hb.2⟩
  exact lt.not_ge (locate_le (P:=fun k => residueAfter a k=1) (lt.trans_le (locate_bound ..)) he)

end BSV2.RAM.Gen
