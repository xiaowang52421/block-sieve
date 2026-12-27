import BSV2.GenAxisMark

/-! Make the auxiliary power-of-radix phase from the existing monic
lift. Drop precisely k radix factors from the global order list. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Supply Seed
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {p d : ℕ} [hp : Fact p.Prime] {L n S : A → ℕ}

variable {k : A → ℕ}

theorem radix_rest {L k : ℕ} (p : ℕ) (h : k ≤ Nat.clog (base p) (6*(L+1))) :
    ((factors p L).drop k).prod = order p L/base p^k := by
  have hk : ((factors p L).take k).prod=base p^k := by
    rw [factors,List.take_append_of_le_length (by simpa using h),
      List.take_replicate, min_eq_left h, List.prod_replicate]
  have he := congrArg List.prod (List.take_append_drop k (factors p L))
  rw [List.prod_append,hk,factors_prod] at he
  rw [← he,Nat.mul_div_cancel_left _ (Nat.pow_pos (base_prime p).pos)]

theorem aux_div {L k : ℕ} (p : ℕ) (h : k ≤ Nat.clog (base p) (6*(L+1))) :
    base p^k ∣ order p L :=
  dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ h) _

namespace Setup

theorem unitOps (h : Setup Γ p n L S) (d : ℕ) : UnitOps (h.field d) :=
  lifted_ops h.smooth h.small (fun x => (h.ready x).smooth.1) _

theorem powerPhase (h : Setup Γ p n L S) (d : ℕ)
    (ck : Calc Γ k) (hk : ∀ x, k x ≤ Nat.clog (base p) (6*(L x+1))) :
    Rotor (h.field d) (fun x =>
      Seed.phase p d (h.ready x).smooth.1 (Nat.pow_pos (base_prime p).pos) (aux_div p (hk x))) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  have sk := (h.smooth.exponent p h.small).2.mono hk
  have sm : Short Γ.toFrame (fun x => base p^k x) :=
    ((Bound.const 18).mul (h.small.add (.const 1))).mono fun x =>
      (Nat.pow_le_pow_right (base_prime p).pos (hk x)).trans (aux_bounds p (L x)).2.le
  refine ⟨(Calc.const (base p)).exp (fun _ => (base_prime p).pos) ck sk (sm.larger Γ.le),sm,?_⟩
  have v := (Elt.gen (h.field d)).powConst (p^d)
  have l := (h.smooth.factors p h.small).drop ck
  apply (v.powProduct l (h.small.add (.const 3)) (fun x a ha =>
    (factors_prime p (L x) a (List.mem_of_mem_drop ha)).2)).congr
  intro x
  rw [radix_rest p (hk x)]
  rfl

end Setup

end BSV2.RAM.Gen
