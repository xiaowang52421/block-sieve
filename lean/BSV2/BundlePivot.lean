import BSV2.BundleEnumerate

/-! The pivot is selected from actual page rows. Its rank and packet
count are exactly the ones used in the global accounting lemmas. -/
namespace BSV2.Bundle
open Boundary RAM.Factors Finset
variable {n v i j k b : ℕ}

def cutRank (n v : ℕ) := rank v (pivot v (cap n))
def front (n v : ℕ) := part v (cutRank n v)
def suffixPart (n v : ℕ) := rest v (cutRank n v)
def rootCount (n v : ℕ) := tau (suffixPart n v)

theorem cutRank_le (n v : ℕ) : cutRank n v ≤ degree v := rank_le ..
theorem cutRank_prime (l : Large n b) (v : ℕ) :
    prime v (cutRank n v) = pivot v (cap n) :=
  prime_at (mem_filter.mp (pivot_mem v l.cap_pos)).1

theorem front_fit (l : Large n b) (v : ℕ) : tau (front n v) ≤ cap n := by
  rw [front,part,cutRank_prime l]
  exact (pivot_valid v l.cap_pos).1

theorem front_cut (n : ℕ) (hv : 0<v) : Cut v (front n v) (suffixPart n v) :=
  row_cut hv _

theorem root_count (l : Large n b) (hv : 0<v) :
    rootCount n v = (packetRoots v (cap n)).card := by
  rw [rootCount,suffixPart,rest,cutRank_prime l,packetRoots,tailDivisors_eq hv]
  rfl

theorem tau_chain (hij : i ≤ j) (hj : j ≤ degree v) : tau (part v i) ≤ tau (part v j) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    rw [tau_step hj]
    exact (ih (Nat.le_of_lt_succ hij) (by omega)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem fits_iff (l : Large n b) (hi : i<degree v) :
    tau (part v (i+1)) ≤ cap n ↔ i<cutRank n v := by
  refine ⟨fun h => ?_,fun h => (tau_chain h (cutRank_le n v)).trans (front_fit l v)⟩
  have hp := (prime_next hi).1
  have he := (pivot_valid v l.cap_pos).2 (prime v (i+1)) hp
  have hl : prime v (i+1) ≤ pivot v (cap n) :=
    le_of_not_gt (fun hh => (he hh).not_ge h)
  have ht := rank_mono v hl
  rw [rank_prime hi] at ht
  exact ht

theorem root_tasks (l : Large n b) (v : ℕ) (hv : 0<v) :
    (∑ c ∈ (suffixPart n v).divisors, visits n v (cutRank n v) c) =
      traversalAt n.sqrt v (cap n) := by
  unfold traversalAt packetRoots visits suffixPart rest
  rw [tailDivisors_eq hv,descending_eq (cutRank_le n v),cutRank_prime l]

end BSV2.Bundle
