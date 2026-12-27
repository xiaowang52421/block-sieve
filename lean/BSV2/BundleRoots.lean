import BSV2.BundleChoose

/-! The tail index enumerates precisely the packet roots. A complete
reverse pass realizes the contribution for one integer v. -/
namespace BSV2.Bundle
open Finset Boundary Mixed BlockSieve.Digits ArithmeticFunction
variable {n b v k t : ℕ}

def root (n v k : ℕ) := value (axes (suffixPart n v)) k
def complement (n v k : ℕ) := rootCount n v-1-k
def mult (n v : ℕ) := tau (front n v)
def forwardNode (n v k : ℕ) : Node :=
  ⟨cutRank n v,root n v k,cardFactors (root n v k)⟩
def backNode (n v k : ℕ) : Node := ⟨cutRank n v,root n v k,0⟩

theorem vol_eq (n : ℕ) (hv : 0<v) :
    volume (axes (suffixPart n v)) = rootCount n v :=
  volume_eq (front_cut n hv).right

theorem root_mem (hv : 0<v) (hk : k<rootCount n v) :
    root n v k ∈ (suffixPart n v).divisors :=
  value_mem (front_cut n hv).right (by rwa [vol_eq n hv])

theorem root_index (hv : 0<v) (hk : k<rootCount n v) :
    index (axes (suffixPart n v)) (root n v k) = k :=
  index_value (valid_axes _) (by rwa [vol_eq n hv])

theorem root_value (hv : 0<v) (hk : k<rootCount n v) :
    value (axes v) (k*mult n v) = root n v k := by
  have he := (front_cut n hv).pick_tail hk
  rwa [last_pick hv] at he

theorem root_mul_le (hv : 0<v) (hk : k<rootCount n v) : k*mult n v < tau v := by
  rw [(front_cut n hv).tau_eq,Nat.mul_comm (tau (front n v))]
  exact Nat.mul_lt_mul_of_pos_right hk (tau_pos (front_cut n hv).left)

theorem complement_lt (hk : k < rootCount n v) : complement n v k < rootCount n v := by
  unfold complement; omega

theorem root_complement (hv : 0<v) (hk : k<rootCount n v) :
    root n v (complement n v k) = suffixPart n v / root n v k := by
  unfold root complement
  rw [← vol_eq n hv]
  exact value_complement (front_cut n hv).right (by rwa [vol_eq n hv])

theorem root_sum {E : Type} [AddCommMonoid E] (n : ℕ) (hv : 0<v) (g : ℕ → E) :
    ∑ k ∈ range (rootCount n v), g (root n v k) = ∑ c ∈ (suffixPart n v).divisors, g c := by
  rw [← vol_eq n hv]
  exact sum_divisors (front_cut n hv).right g

theorem forward_sound (l : Large n b) (o : Ordinary n v) (hk : k<rootCount n v) :
    Node.Sound n v (forwardNode n v k) := by
  refine Node.Sound.root o.pos (cutRank_le n v) (root_mem o.pos hk) (front_fit l v) ?_
  have hh := (front_cut n o.pos).member
    (Nat.one_mem_divisors.mpr (front_cut n o.pos).left.ne') (root_mem o.pos hk)
  rw [Nat.mul_one] at hh
  have := omega_le hh
  have := l.step_le
  have := o.gap
  omega

theorem back_sound (l : Large n b) (o : Ordinary n v) (hk : k<rootCount n v) :
    Node.Sound n v (backNode n v k) :=
  Node.Sound.root o.pos (cutRank_le n v) (root_mem o.pos hk) (front_fit l v) (Nat.zero_le _)

theorem forward_value (o : Ordinary n v) (hk : k<rootCount n v) (F : ℕ → ZMod b) :
    Node.forward n v F (forwardNode n v k) = row n v (front n v) F k := by
  have he := (front_cut n o.pos).row_at o.gap F (root_mem o.pos hk)
  rw [root_index o.pos hk] at he
  exact he.symm

theorem row_bound [NeZero b] (l : Large n b) (o : Ordinary n v) (F : ℕ → ZMod b) (k : ℕ) :
    row n v (front n v) F k < limit n := by
  have z := l.light o.count F F
  have h : ∑ d ∈ v.divisors, weights F d < base n := z.first.trans_le (by have := z.room; omega)
  exact (Radix.chunk_lt (span_pos n (front_cut n o.pos).left) h _ _).trans_le
    (Nat.pow_le_pow_right (base_pos _) (span_le (front_fit l v)))

end BSV2.Bundle
