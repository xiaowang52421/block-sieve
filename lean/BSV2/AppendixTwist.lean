import BSV2.AppendixSkew

/-!
Concrete weighted cyclic shifts on b^h independent rows. Read indices
advance by one, so the commutation order is the transpose of the displayed
basis-vector convention in Appendix A.
-/
namespace BSV2.Appendix
open Finset
variable {R A J : Type} [CommRing R] [Ring A] [Algebra R A] {b : ℕ}
  [LinearOrder J]

theorem skew_family (F : Phase R b) (T : J → A) (h : ∀ i j, i < j →
    T i*T j = F.root • (T j*T i)) (s : Finset J) :
    (∑ i ∈ s, T i)^b = ∑ i ∈ s, T i^b := by
  induction s using Finset.induction_on_max with
  | empty => simp [zero_pow F.pos.ne']
  | insert a s hs ih =>
    have hnot : a ∉ s := fun ha => (hs _ ha).false
    have hc : (∑ i ∈ s, T i)*T a = F.root • (T a*∑ i ∈ s, T i) := by
      rw [sum_mul,mul_sum,smul_sum]
      exact sum_congr rfl fun i hi => h i a (hs i hi)
    rw [sum_insert hnot,sum_insert hnot,skew_sum_pow F hc,ih]

def bump (b : ℕ) (i : J) : Vec b J := Pi.single i 1

theorem bump_self (i : J) : bump b i i = 1 := Pi.single_eq_same .. 

theorem bump_other {i j : J} (h : j ≠ i) : bump b i j = 0 := Pi.single_eq_of_ne h _

variable [Fintype J]

def earlier (i : J) (r : Vec b J) : ZMod b := ∑ j with j < i, r j

theorem earlier_bump (i j : J) (r : Vec b J) (a : ZMod b) :
    earlier j (r+a • bump b i) = earlier j r + (if i<j then a else 0) := by
  rw [earlier,earlier]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,bump,Pi.single_apply,
    sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_filter,mem_univ,true_and]

theorem earlier_step (i j : J) (r : Vec b J) :
    earlier j (r+bump b i) = earlier j r + (if i<j then 1 else 0) := by
  simpa using earlier_bump i j r 1

variable [NeZero b]

omit [NeZero b] in
theorem χ_one (F : Phase R b) : χ F 1 = F.root := by simpa using χ_nat F 1

def twist (F : Phase R b) (c : J → ZMod b → R) (i : J) : Matrix (Vec b J) (Vec b J) R :=
  Matrix.of fun r s =>
    if r+bump b i = s then χ F (earlier i r)*c i (r i) else 0

theorem twist_apply (F : Phase R b) (c : J → ZMod b → R) (i : J)
    (x : Vec b J → R) (r : Vec b J) :
    (twist F c i).mulVec x r = χ F (earlier i r)*c i (r i)*x (r+bump b i) := by
  simp only [twist,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul]
  rw [Fintype.sum_ite_eq]

theorem twists_commute (F : Phase R b) (c : J → ZMod b → R) (i j : J) (h : i < j) :
    twist F c i * twist F c j = F.root • (twist F c j * twist F c i) := by
  apply Matrix.mulVec_injective
  funext x r
  simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,Pi.smul_apply,smul_eq_mul,
    twist_apply,earlier_step,Pi.add_apply,bump_other h.ne,bump_other h.ne',
    h,not_lt_of_ge h.le,ite_true,ite_false,add_zero,χ_add,χ_one]
  rw [add_right_comm r (bump b i) (bump b j)]
  ring

theorem twist_power (F : Phase R b) (c : J → ZMod b → R) (i : J)
    (n : ℕ) (x : Vec b J → R) (r : Vec b J) :
    ((twist F c i)^n).mulVec x r =
      χ F (earlier i r)^n * (∏ t ∈ range n, c i (r i+t)) * x (r+(n:ZMod b) • bump b i) := by
  induction n generalizing x with
  | zero => simp [Matrix.one_mulVec]
  | succ n ih =>
    rw [pow_succ (twist F c i),← Matrix.mulVec_mulVec,ih,twist_apply,earlier_bump,
        ite_eq_right (lt_irrefl i),add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,bump_self,
        mul_one,pow_succ,prod_range_succ,Nat.cast_succ,add_smul,one_smul,
        ← add_assoc r ((n:ZMod b) • bump b i)]
    ring

theorem cyclic_prod (a : ZMod b → R) (r : ZMod b) :
    (∏ t ∈ range b, a (r+t)) = ∏ t, a t := by
  rw [← prod_values (fun t => a (r+t)) (b:=b)]
  simp only [ZMod.natCast_zmod_val]
  exact Equiv.prod_comp (Equiv.addLeft r) a

theorem twist_period (F : Phase R b) (c : J → ZMod b → R) (i : J) :
    (twist F c i)^b = (∏ t, c i t) • (1 : Matrix (Vec b J) (Vec b J) R) := by
  apply Matrix.mulVec_injective
  funext x r
  rw [twist_power,χ_period,one_mul,cyclic_prod,ZMod.natCast_self,zero_smul,add_zero,
      Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul]

def amplifier (F : Phase R b) (c : J → ZMod b → R) := ∑ i, twist F c i

theorem amplifier_power (F : Phase R b) (c : J → ZMod b → R) :
    (amplifier F c)^b = (∑ i, ∏ t, c i t) • (1 : Matrix (Vec b J) (Vec b J) R) := by
  rw [amplifier,skew_family F _ (twists_commute F c),sum_smul]
  exact sum_congr rfl fun i _ => twist_period F c i

end BSV2.Appendix
