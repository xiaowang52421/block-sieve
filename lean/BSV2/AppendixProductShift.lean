import BSV2.ShortMultiply

/-! Natural-indexed coefficient arrays. The auxiliary extension exists
only in the correctness argument. Rotation, truncation and the last
block subtraction below are explicit on base-ring coefficients. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]

def takeAt (u : ℕ) (x : ℕ → R) := fun i : Fin u => x i.val
def pad (u : ℕ) (x : ℕ → R) (i : ℕ) := if i<u then x i else 0
def poly (z : E) (u : ℕ) (x : ℕ → R) :=
  ∑ i ∈ range u, algebraMap R E (x i)*z^i

theorem poly_decode (B : PowerVec R E c) (x : ℕ → R) :
    poly B.T c x = B.decode (takeAt c x) :=
  (Fin.sum_univ_eq_sum_range (fun i => algebraMap R E (x i)*B.T^i) c).symm

theorem poly_pad (z : E) (hu : u ≤ n) (x : ℕ → R) :
    poly z n (pad u x) = poly z u x := by
  unfold poly
  rw [← sum_subset (range_mono hu) (f:=fun i => algebraMap R E (pad u x i)*z^i) (by
    intro i _ hi
    simp [pad,mt mem_range.mpr hi])]
  exact sum_congr rfl fun i hi => by rw [pad,ite_eq_left (mem_range.mp hi)]

def back (n d i : ℕ) := (i+(n-d%n))%n
def rotate (n c d : ℕ) (x : ℕ → R) (i : ℕ) := pad c x (back n d i)

theorem back_right (d : ℕ) (hi : i<n) : back n d ((i+d%n)%n)=i := by
  have h := Nat.mod_lt d (Nat.zero_lt_of_lt hi)
  rw [back,Nat.mod_add_mod,add_assoc,Nat.add_sub_of_le h.le,Nat.add_mod_right,Nat.mod_eq_of_lt hi]

theorem back_left (d : ℕ) (hi : i<n) : (back n d i+d%n)%n=i := by
  have h := Nat.mod_lt d (Nat.zero_lt_of_lt hi)
  rw [back,Nat.mod_add_mod,add_assoc,Nat.sub_add_cancel h.le,Nat.add_mod_right,Nat.mod_eq_of_lt hi]

theorem poly_rotate {z : E} (hz : z^n=1) (hc : c≤n) (d : ℕ) (x : ℕ → R) :
    poly z n (rotate n c d x) = z^d * poly z c x := by
  rw [← poly_pad z hc x]
  unfold poly
  rw [mul_sum]
  symm
  refine sum_bij' (fun i _ => (i+d%n)%n) (fun i _ => back n d i)
    (fun i hi => mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt (mem_range.mp hi))))
    (fun i hi => mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt (mem_range.mp hi))))
    (fun i hi => back_right d (mem_range.mp hi))
    (fun i hi => back_left d (mem_range.mp hi)) ?_
  intro i hi
  rw [rotate,back_right d (mem_range.mp hi),Nat.add_mod_mod,
    ← Short.power_mod hz (i+d),pow_add]
  ac_rfl

def foldPair (n c : ℕ) (x : ℕ → R) (i : ℕ) :=
  pad (2*c) x i + pad (2*c) x (n+i)

theorem poly_foldPair {z : E} (hz : z^n=1) (hc : c≤n) (x : ℕ → R) :
    poly z n (foldPair n c x) = poly z (2*c) x := by
  rw [← poly_pad z (by omega : 2*c ≤ n+n) x]
  simp only [poly,foldPair,map_add,add_mul,sum_add_distrib,sum_range_add,
    pow_add,hz,one_mul]


end BSV2.Appendix.Product
