import BSV2.Vandermonde

/-! One column of the inverse Vandermonde matrix, generated in increasing point order over a commutative ring. -/
namespace BSV2.Coding.Lagrange
open Polynomial Finset Matrix
noncomputable section
variable {A : Type} [CommRing A] {k t : ℕ} {z : Fin k → A} {i j : Fin k}

def extend (x y : A) (f : A[X]) := C (Ring.inverse (x-y)) * ((X-C y)*f)

def col (z : Fin k → A) (i : Fin k) : ℕ → A[X]
  | 0 => 1
  | t+1 =>
    if h : t<k then
      if i.val=t then col z i t else extend (z i) (z ⟨t,h⟩) (col z i t)
    else col z i t

theorem step (ht : t<k) :
    col z i (t+1) =
      if i.val=t then col z i t else extend (z i) (z ⟨t,ht⟩) (col z i t) := by
  simp only [col,ht,↓reduceDIte]

theorem extend_degree (x y : A) (f : A[X]) : (extend x y f).natDegree ≤ f.natDegree+1 := by
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  exact natDegree_mul_le.trans ((Nat.add_le_add_right (natDegree_X_sub_C_le y) _).trans_eq
    (Nat.add_comm ..))

theorem degree (ht : t≤k) :
    (col z i t).natDegree ≤ t - if i.val<t then 1 else 0 := by
  induction t with
  | zero => simp [col]
  | succ t ih =>
    specialize ih (by omega)
    rw [step (by omega)]
    by_cases e : i.val=t
    · rw [ite_eq_left e,ite_eq_left (show i.val<t+1 by omega)]
      rw [ite_eq_right (show ¬i.val<t by omega)] at ih
      exact ih
    rw [ite_eq_right e]
    apply (extend_degree ..).trans
    by_cases he : i.val<t
    · rw [ite_eq_left he] at ih
      rw [ite_eq_left (show i.val<t+1 by omega)]
      omega
    rw [ite_eq_right he] at ih
    rw [ite_eq_right (show ¬i.val<t+1 by omega)]
    exact Nat.succ_le_succ ih

theorem small (z : Fin k → A) (i : Fin k) : (col z i k).natDegree < k := by
  have h := degree (i:=i) (z:=z) (le_refl k)
  rw [ite_eq_left i.isLt] at h
  exact h.trans_lt (Nat.sub_lt (Fin.pos i) Nat.one_pos)

end

end BSV2.Coding.Lagrange
