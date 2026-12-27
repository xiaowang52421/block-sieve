import BSV2.GenSetup

/-! The phase uses the factors outside the selected prefix. The
inverse of the length is a lookup on a fixed finite ring. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Supply Seed
variable {A : Type} {Γ : Scope A} {p b : ℕ} {a n L S : A → ℕ}

theorem Calc.finite (g : ℕ → ℕ) (k : ℕ) (c : Calc Γ a) (ha : ∀ x, a x<k) :
    Calc Γ (fun x => g (a x)) := by
  induction k generalizing A with
  | zero => exact (Calc.const 0).congr fun x => False.elim (Nat.not_lt_zero _ (ha x))
  | succ k ih =>
    apply (c.test (.const k)).cases
    · intro B Δ f p he
      exact (Calc.const (g k)).congr fun _ => by simp only [he]
    intro B Δ f p he
    exact ih (c.scope p) (fun y => by have := ha (f y); have := he y; omega)

theorem Residue.map [NeZero b] {z : A → ZMod b} (h : Residue Γ z) (g : ZMod b → ZMod b) :
    Residue Γ (fun x => g (z x)) :=
  (h.val.finite (fun i => (g (i:ZMod b)).val) b (fun _ => ZMod.val_lt _)).congr
    fun _ => by simp only [ZMod.natCast_zmod_val]

def remaining (p L : ℕ) (r : ℕ) :=
  List.replicate (Nat.clog (base p) (6*(L+1))) (base p) ++
    ((usable p L).sort (· ≤ ·)).drop r

theorem remaining_le {p L r q : ℕ} (h : q ∈ remaining p L r) : q ≤ L+3 := by
  apply (factors_prime p L q _).2
  rcases List.mem_append.mp h with h|h
  · exact List.mem_append_left _ h
  exact List.mem_append_right _ (List.mem_of_mem_drop h)

theorem remaining_prod (n p L S e : ℕ) :
    (remaining p L (primes n p L S e).length).prod = order p L/(primes n p L S e).prod := by
  have hp : 0<(primes n p L S e).prod := chosen_pos ..
  have he : primes n p L S e <+: (usable p L).sort (· ≤ ·) := prefix_sub ..
  have ht := List.take_append_drop (primes n p L S e).length ((usable p L).sort (· ≤ ·))
  rw [prefix_take he] at ht
  have HH := congrArg List.prod ht
  rw [List.prod_append,sorted_prod] at HH
  rw [remaining,List.prod_append,List.prod_replicate,order,goodPrimes,← HH,
    ← Nat.mul_assoc,Nat.mul_comm (aux p L),Nat.mul_assoc,Nat.mul_div_cancel_left _ hp]
  rfl

namespace Setup
variable [Fact p.Prime]

theorem tail (h : Setup Γ p n L S) :
    Seq Γ (fun x => remaining p (L x)
      (primes (n x) p (L x) (S x) (Seed.rank p (L x))).length) := by
  obtain ⟨e,he⟩ := h.smooth.exponent p h.small
  exact (Seq.replicate e he (.const (base p))).append
    ((h.smooth.usable p h.small).drop h.list.length)

theorem root (h : Setup Γ p n L S) (d : ℕ) :
    Elt (h.field d) (fun x => twist p d (L x) (Seed.period (n x) p (L x) (S x))) := by
  have : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  have G := (Elt.gen (h.field d)).powConst (p^d)
  refine (G.powProduct h.tail (h.small.add (.const 3)) (fun _ _ => remaining_le)).congr ?_
  intro x
  rw [remaining_prod]
  rfl

theorem inv (h : Setup Γ p n L S) (d : ℕ) :
    Elt (h.field d) (fun x => scale p d (L x) (Seed.period (n x) p (L x) (S x))) := by
  have : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  exact Elt.scalar (h.field d) ((Residue.ofNat (b:=p^(d+1)) h.period).map (·⁻¹))

end Setup
end BSV2.RAM.Gen
