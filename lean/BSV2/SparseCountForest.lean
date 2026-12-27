import BSV2.SparseCountBlocks

/-!
Build the dyadic forest of LocalChecks from the actual address. The score
and every positive-depth hit count agree exactly with consecutive blocks of
the original axis array, not an arbitrary forest supplied by a hypothesis.
-/
namespace BSV2.SparseCount
open Finset BlockSieve
variable {G ell i n m : ℕ} {I : Fin G → Type}

theorem rectangle {M : Type} [AddCommMonoid M] (f : ℕ → M) (m d : ℕ) :
    (∑ j ∈ range m, ∑ r ∈ range d, f (j*d+r)) = ∑ z ∈ range (m*d), f z := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]

def mkTree (f : ℕ → ℤ) (hf : ∀ a, f a ≤ 1) : (n : ℕ) → ℕ → Tree n
  | 0, u => .leaf (f u) (hf u)
  | n+1, u => .join (mkTree f hf n u) (mkTree f hf n (u+2^n))

theorem window_add (f : ℕ → ℤ) (u a b : ℕ) :
    windowSum f u (a+b) = windowSum f u a + windowSum f (u+a) b := by
  simp only [windowSum,sum_range_add,add_assoc]

theorem mkTree_score (f : ℕ → ℤ) (hf : ∀ a, f a ≤ 1) (n u : ℕ) :
    (mkTree f hf n u).score = windowSum f u (2^n) := by
  induction n generalizing u with
  | zero => simp [mkTree,Tree.score,windowSum]
  | succ n ih => rw [mkTree,Tree.score,ih,ih,pow_succ,mul_two,window_add]

def indicator (f : ℕ → ℤ) (ell i u : ℕ) :=
  if (line ell (2^i):ℤ) < windowSum f u (2^i) then 1 else 0

theorem mkTree_hits (f : ℕ → ℤ) (hf : ∀ a, f a ≤ 1) (ell u : ℕ)
    (hi : 1 ≤ i) (hn : i ≤ n) :
    (mkTree f hf n u).hits (cut ell) i =
      ∑ j ∈ range (2^(n-i)), indicator f ell i (u+j*2^i) := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    rw [mkTree,Tree.hits]
    by_cases h : i = n+1
    · subst i
      rw [ite_eq_left rfl,mkTree_score,mkTree_score,Nat.sub_self,pow_zero,sum_range_one,
          zero_mul,add_zero,indicator,pow_succ 2 n,mul_two,window_add]
      simp only [cut,line,pow_succ 2 n,mul_two]
      rfl
    · have hin : i ≤ n := by omega
      rw [ite_eq_right h,ih _ hin,ih _ hin,Nat.sub_add_comm hin,pow_succ 2 (n-i),
          mul_two,sum_range_add]
      congr 1
      exact sum_congr rfl fun j _ => by
        rw [add_mul,← pow_add,Nat.sub_add_cancel hin,add_assoc]

def mkForest (f : ℕ → ℤ) (hf : ∀ a, f a ≤ 1) (m n : ℕ) :=
  (List.range m).map fun j => mkTree f hf n (j*2^n)

theorem mkForest_length (f : ℕ → ℤ) (hf : ∀ a, f a ≤ 1) (m n : ℕ) :
    (mkForest f hf m n).length = m := by simp [mkForest]

theorem mkForest_score (f : ℕ → ℤ) (hf : ∀ a, f a ≤ 1) (m n : ℕ) :
    ((mkForest f hf m n).map Tree.score).sum = ∑ a ∈ range (m*2^n), f a := by
  rw [mkForest,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
      ← rectangle]
  exact sum_congr rfl fun j _ => mkTree_score f hf n (j*2^n)

theorem mkForest_hits (f : ℕ → ℤ) (hf : ∀ a, f a ≤ 1) (m ell : ℕ)
    (hi : 1 ≤ i) (hn : i ≤ n) :
    forestHits (cut ell) (mkForest f hf m n) i =
      ∑ j ∈ range (m*2^(n-i)), indicator f ell i (j*2^i) := by
  rw [forestHits,mkForest,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
      ← rectangle]
  refine sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply,mkTree_hits f hf _ _ hi hn]
  exact sum_congr rfl fun r _ => by rw [add_mul,mul_assoc j,← pow_add,Nat.sub_add_cancel hn]

theorem block_count (hg : m*2^n = G) (hn : i ≤ n) : G/2^i = m*2^(n-i) := by
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hn,hg]

theorem active_count (w : ∀ i, I i → ℤ) (x : Address I) (ell i : ℕ) :
    (active w ell (2^i) x).card =
      ∑ j ∈ range (G/2^i), indicator (axisValue w x) ell i (j*2^i) := by
  rw [active,card_eq_sum_ones,sum_filter]
  exact sum_congr rfl fun j hj => by
    rw [score_chunk _ _ (by positivity) (mem_range.mp hj)]
    rfl

variable [∀ i, Fintype (I i)]

def addressForest (w : ∀ i, I i → ℤ) (hw : Balanced w) (x : Address I) (m n : ℕ) :=
  mkForest (axisValue w x) (axisValue_le hw x) m n

theorem addressForest_score (w : ∀ i, I i → ℤ) (hw : Balanced w) (x : Address I)
    (hg : m*2^n = G) :
    ((addressForest w hw x m n).map Tree.score).sum = score w univ x := by
  rw [addressForest,mkForest_score,hg,total_score]

theorem addressForest_hits (w : ∀ i, I i → ℤ) (hw : Balanced w) (x : Address I)
    (ell : ℕ) (hg : m*2^n = G) (hi : 1 ≤ i) (hn : i ≤ n) :
    forestHits (cut ell) (addressForest w hw x m n) i = (active w ell (2^i) x).card := by
  rw [addressForest,mkForest_hits _ _ _ _ hi hn,active_count,block_count hg hn]

end BSV2.SparseCount
