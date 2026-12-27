import BSV2.SparseCountEval

/-!
One concrete way to supply NodeLaw. At a node of width x allow a fixed
inflation c in convolution length, up to bits(cx)+1 rounds, an extra linear
pass in each round, and a fixed polynomial in the extension dimension u.
-/
namespace BSV2.SparseCount
open ShortCost
variable {H ell x c C k lam q : ℕ}

def shortNode (lam C c k : ℕ) (hl : lam=2 ∨ lam=3) (u x : ℕ) :=
  (u+1)^k * (bits (c*x)+1) * (work lam C hl (c*x) + C*(c*x))

theorem nodeBits (he : 16 ≤ ell) (hH : H < 2^ell) (hc : 1 ≤ c) (hc' : c ≤ ell)
    (hx : 1 ≤ x) (hx' : x ≤ 4*H+1) : bits (c*x)+1 ≤ ell^2 := by
  have h1 : c*x < 2^(2*ell+3) := by
    have h2 : c < 2^ell := hc'.trans_lt Nat.lt_two_pow_self
    have h3 : x < 2^(ell+3) := by rw [pow_add]; omega
    exact (Nat.mul_lt_mul_of_lt_of_lt h2 h3).trans_eq (by rw [← pow_add]; congr 1; omega)
  have h2 := Nat.log_lt_of_lt_pow (by positivity : c*x ≠ 0) h1
  have h3 := Nat.mul_le_mul_right ell he
  rw [bits,sq]
  omega

theorem work_linear (hl : lam=2 ∨ lam=3) (C x : ℕ) :
    work lam C hl x + C*x ≤ 2^33*C*x*(bits x)^32 := by
  have hp := bits_pos x
  have h1 : C*x ≤ 2^32*C*x*(bits x)^32 :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^32))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  exact (Nat.add_le_add (work_le hl C x) h1).trans_eq (by ring)

theorem nodeLaw_short (he : 16 ≤ ell) (hH : H < 2^ell)
    (hc : 1 ≤ c) (hc' : c ≤ ell) (hC : C ≤ ell)
    (hl : lam=2 ∨ lam=3) (hk : 77+2*k ≤ q) :
    NodeLaw H ell q (shortNode lam C c k hl) := by
  intro u hu x hx hx'
  have hsq : u+1 ≤ ell^2 := by
    have := Nat.mul_le_mul_right ell he
    rw [sq]
    omega
  have hb := nodeBits he hH hc hc' hx hx'
  have ht : 2^33 ≤ ell^9 :=
    (by decide : (2:ℕ)^33 ≤ 16^9).trans (Nat.pow_le_pow_left he 9)
  calc
    _ ≤ (ell^2)^k * ell^2 * (ell^9 * ell * (ell*x) * (ell^2)^32) := by
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hsq _) hb)
        ((work_linear hl _ _).trans ?_)
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul ht hC) (Nat.mul_le_mul_right _ hc'))
        (Nat.pow_le_pow_left (by omega) _)
    _ = ell^(77+2*k)*x := by rw [pow_add,pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk)

theorem nodeLaw_of_local {f : ℕ → ℕ → ℕ}
    (he : 16 ≤ ell) (hH : H < 2^ell)
    (hc : 1 ≤ c) (hc' : c ≤ ell) (hC : C ≤ ell)
    (hl : lam=2 ∨ lam=3) (hk : 77+2*k ≤ q)
    (hf : ∀ u ≤ 2*ell, ∀ x, 1 ≤ x → x ≤ 4*H+1 → f u x ≤ shortNode lam C c k hl u x) :
    NodeLaw H ell q f :=
  fun u hu x hx hx' => (hf u hu x hx hx').trans
    (nodeLaw_short he hH hc hc' hC hl hk u hu x hx hx')

end BSV2.SparseCount
