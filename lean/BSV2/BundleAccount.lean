import BSV2.BundleTable

/-! The meaning of a table of pending contributions. The invariant
is pointwise in the requested output, not just a checksum. -/
namespace BSV2.RAM.Prefix
open Finset BSV2.Bundle
open Radix (Clean trim)
open BSV2.Bundle renaming slots → packetSlots, limit → packetLimit
variable {n b a d v i w x t L : ℕ} {m u : Mem}

def keys (n : ℕ) := (initial n.sqrt ×ˢ range (n+1)).filter fun p => p.2 ≤ degree p.1

theorem keys_iff {p : ℕ × ℕ} : p ∈ keys n ↔ Legal n p.1 p.2 := by
  rw [keys,mem_filter,mem_product,mem_range]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.lt_succ_of_le h.level⟩,h.2⟩⟩

def total (b n a : ℕ) (m : Mem) (t : ℕ) : ZMod b :=
  ∑ p ∈ keys n, give b n p.1 p.2 (m (location a n p.1 p.2)) t

def Account (b n a : ℕ) (m : Mem) :=
  ∀ v i, Legal n v i → Clean (base n) b (packetSlots n) (m (location a n v i))

theorem account_fixed (h : Account b n a m) (hk : Keeps d L m u) (hd : a+capacity n ≤ d) :
    Account b n a u ∧ total b n a u = total b n a m := by
  have he (v i) (hi : Legal n v i) : u (location a n v i) = m (location a n v i) :=
    hk _ (Or.inl ((hi.location a).2.trans_le hd))
  refine ⟨fun v i hi => by rw [he _ _ hi]; exact h v i hi,?_⟩
  funext t
  exact sum_congr rfl fun p hp => by rw [he _ _ (keys_iff.mp hp)]

theorem Account.write_cell (h : Account b n a m)
    (hw : Clean (base n) b (packetSlots n) w) :
    Account b n a (write m (location a n v i) w) := by
  intro u j hu
  rw [write]
  split
  · exact hw
  · exact h u j hu

theorem account_write (hv : Legal n v i) (m : Mem) (b a w t : ℕ) :
    total b n a (write m (location a n v i) w) t =
      total b n a m t + give b n v i w t - give b n v i (m (location a n v i)) t := by
  have hh : (v,i) ∈ keys n := keys_iff.mpr hv
  have he {p : ℕ × ℕ} (hp : p ∈ (keys n).erase (v,i)) :
      location a n p.1 p.2 ≠ location a n v i := by
    intro he
    obtain ⟨hn,hp⟩ := mem_erase.mp hp
    obtain ⟨h₁,h₂⟩ := key_inj (keys_iff.mp hp) hv (Nat.add_left_cancel he)
    exact hn (Prod.ext h₁ h₂)
  unfold total
  rw [← add_sum_erase _ _ hh,← add_sum_erase (keys n)
    (fun p => give b n p.1 p.2 (m (location a n p.1 p.2)) t) hh]
  have hh' :
      (∑ p ∈ (keys n).erase (v,i), give b n p.1 p.2
        ((write m (location a n v i) w) (location a n p.1 p.2)) t) =
      ∑ p ∈ (keys n).erase (v,i), give b n p.1 p.2 (m (location a n p.1 p.2)) t :=
    sum_congr rfl fun p hp => by rw [write,ite_eq_right (he hp)]
  rw [hh']
  simp only [write,↓reduceIte]
  ring

def post (b n a v i x : ℕ) (m : Mem) :=
  write m (location a n v i) (trim (base n) b (m (location a n v i)+x))

theorem Account.posted (h : Account b n a m) (l : Large n b) (hv : Legal n v i)
    (hw : Clean (base n) b (packetSlots n) w) :
    Account b n a (post b n a v i w m) ∧
    ∀ t, total b n a (post b n a v i w m) t = total b n a m t + give b n v i w t := by
  refine ⟨h.write_cell ((h v i hv).merge hw l.radix),fun t => ?_⟩
  rw [post,account_write hv]
  unfold give
  rw [return_merge (h v i hv) hw l.radix]
  ring

end BSV2.RAM.Prefix
