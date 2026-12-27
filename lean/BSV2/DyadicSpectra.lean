import BSV2.DyadicCarry

/-! The buffer interpretation for the forward and inverse passes. -/
namespace BSV2.Dyadic
open Finset
variable {X Q L N d r k : ℕ}

theorem within (hd : d < Q) (hr : r < L) : d*L+r < Q*L := by
  have h := Nat.mul_le_mul_right L hd
  rw [Nat.succ_mul] at h
  omega

theorem qr (hr : r < L) : (d*L+r)/L=d ∧ (d*L+r)%L=r := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < L),Nat.div_eq_of_lt hr,
    Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  exact ⟨rfl,rfl⟩

def pad (K : ℕ) (x : ℕ → Ring X) (i : ℕ) := if i<K then x i else 0
def sliced (L : ℕ) (x : ℕ → Ring X) (z u : ℕ) := x (z*L+u)

def phaseN (hx : 0<X) (hd : N ∣ 2*X) (he : N = 2^k) : Phase (Ring X) N where
  pos := by rw [he]; positivity
  root := root X N
  inv := inverseScale X k
  periodic := root_period hd
  sep := by rw [he] at hd ⊢; exact (phase hx hd).sep
  scale := by rw [he] at hd ⊢; exact scale_eq hx hd

theorem pad_columns (x : ℕ → Ring X) (hx : 0 < X) (hd : 2*Q ∣ 2*X) (he : 2*Q = 2^k)
    (z : ℕ) (hr : r<L) :
    layer X (2*Q) L (pad (Q*L) x) (z*L+r) = columns (phaseN hx hd he) L x z r := by
  rw [layer_at _ hr,strand,show range (2*Q)=range (Q+Q) by rw [two_mul],sum_range_add]
  have h (j : ℕ) : pad (Q*L) x ((Q+j)*L+r) = 0 := by
    have h1 := Nat.mul_le_mul_right L (Nat.le_add_right Q j)
    rw [pad,ite_eq_right (by omega)]
  simp only [h,mul_zero,sum_const_zero,add_zero]
  refine sum_congr rfl fun a ha => ?_
  rw [pad,ite_eq_left (within (mem_range.mp ha) hr)]
  rfl

def reverseIndex (N L d r : ℕ) := ((N-d)%N)*L+r

theorem reverse_lt (hn : 0<N) (hr : r<L) (d : ℕ) : reverseIndex N L d r < N*L :=
  within (Nat.mod_lt _ hn) hr

theorem reverse_eval (x : ℕ → Ring X) (hx : 0 < X) (hd : N ∣ 2*X) (he : N = 2^k)
    (d : ℕ) (hr : r < L) :
    inverseScale X k * layer X N L x (reverseIndex N L d r) =
      (phaseN hx hd he).inverse (fun z => x (z*L+r)) d := by
  rw [reverseIndex,layer_at _ hr,strand_mod x hd]
  unfold strand Phase.inverse
  refine congrArg (fun y => inverseScale X k * y) (sum_congr rfl fun z _ => ?_)
  rw [Nat.mul_comm (N-d) z]
  rfl

end BSV2.Dyadic
