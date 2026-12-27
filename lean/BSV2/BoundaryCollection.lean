import BSV2.BoundaryObserved

/-!
A recursive count for the generated list of packet roots and its actual
arithmetic-progression children. We also allow two scans of all the local
prime data and 16 field operations at every visited node.
-/
namespace BSV2.Boundary
open Finset
variable {n m W H ell v : ℕ}

def scanWidth (v : ℕ) := 1 + ∑ p ∈ v.primeFactors, (v.factorization p + 1)

def scans (n m W : ℕ) := ∑ v ∈ V n m W, scanWidth v

theorem scanWidth_le (v : ℕ) : scanWidth v ≤ 1 + 2*bigOmega v := by
  rw [scanWidth,sum_add_distrib,← card_eq_sum_ones,two_mul]
  exact Nat.add_le_add_left (Nat.add_le_add_left (primeCount_le_omega v) _) _

theorem scans_le (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hell : ell=Nat.clog 2 H+1) (he : 64 ≤ ell) (hw : m ≤ W) :
    scans n m W ≤ 48*W*ell := by
  calc
    _ ≤ ∑ v ∈ V n m W, (1+2*bigOmega v) := sum_le_sum fun _ _ => scanWidth_le _
    _ ≤ _ := by
      rw [sum_add_distrib,← card_eq_sum_ones,← mul_sum]
      have h1 := omega_sum_le hm hH hell hw (big_height hell he)
      have h2 := V_card_le (n:=n) hw
      have h3 : W ≤ W*ell := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith only [h1,h2,h3]

theorem powerRun_sum (p x k : ℕ) (f : ℕ → ℕ) :
    ((powerRun p x k).map f).sum = ∑ j ∈ range k, f (x*p^j) := by
  induction k generalizing x with
  | zero => simp [powerRun]
  | succ k ih =>
    rw [powerRun,List.map_cons,List.sum_cons,ih,sum_range_succ',pow_zero,mul_one,add_comm]
    exact congrArg (· + f x) (sum_congr rfl fun _ _ => by rw [pow_succ',mul_assoc])

/-- A crossing generates the successive c,cp,...,cp^a by powerRun. -/
def visitCount (m v : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 1
  | p::ps, c =>
    if c ≤ m ∧ m < c * prefixProd v p then
      1 + ((powerRun p c (v.factorization p+1)).map (visitCount m v ps)).sum
    else 1

theorem visitCount_eq (m v : ℕ) (ps : List ℕ) (c : ℕ) :
    visitCount m v ps c = 1 + extraNodes m v ps c := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rw [visitCount,extraNodes]
    split
    · rw [powerRun_sum]
      exact congrArg (1 + ·) (sum_congr rfl fun _ _ => ih _)
    · rfl

def walk (m v K : ℕ) :=
  ((rootList v K).map (visitCount m v (descending v (pivot v K)))).sum

theorem walk_eq (m K : ℕ) (hv : 0 < v) : walk m v K = traversalAt m v K := by
  obtain ⟨hnd,he⟩ := rootList_exact hv K
  rw [walk,← List.sum_toFinset _ hnd,he,traversalAt]
  exact sum_congr rfl fun _ _ => visitCount_eq .. 

def nodeWidth (v : ℕ) := 16+2*scanWidth v

def walks (n m W H ell : ℕ) :=
  ∑ v ∈ regular n m W H ell, walk m v (packetCap H ell) * nodeWidth v

theorem nodeWidth_le (hell : ell=Nat.clog 2 H+1) (hv : v ∈ regular n m W H ell) :
    nodeWidth v ≤ 16402*ell^2 := by
  have h1 := regular_omega_le hell hv
  have h2 := scanWidth_le v
  have h3 : 1 ≤ ell^2 := one_le_pow₀ (by omega)
  unfold nodeWidth
  omega

theorem walks_le (hm : m=n.sqrt) (hH : H=Nat.log 2 m+1)
    (hell : ell=Nat.clog 2 H+1) (he : 64 ≤ ell) (hw : m ≤ W) :
    walks n m W H ell ≤ (402703310*16402)*W*ell^9 := by
  calc
    _ ≤ ∑ v ∈ regular n m W H ell, traversalAt m v (packetCap H ell) * (16402*ell^2) := by
      refine sum_le_sum fun v hv => ?_
      rw [walk_eq _ _ (v_pos (mem_regular.mp hv).1)]
      exact Nat.mul_le_mul_left _ (nodeWidth_le hell hv)
    _ ≤ 402703310*W*ell^7*(16402*ell^2) := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (traversal_le hm hH hell hw (cap_domain hell he))
    _ = _ := by ring

/-- Include the dyadic bucket search and the final insertion for each row. -/
def classify (n m W H ell : ℕ) :=
  (levels ell).card + ∑ v ∈ regular n m W H ell, (bucketExp ell v + 1)

theorem classify_le (hH : H=Nat.log 2 m+1)
    (hell : ell=Nat.clog 2 H+1) (he : 64 ≤ ell) (hw : m ≤ W) (n : ℕ) :
    classify n m W H ell ≤ 69*W*ell := by
  have hbig := big_height hell he
  have hpow : H ≤ H^128 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < H) (by decide : 1 ≤ 128))
  have ht : (levels ell).card ≤ W*ell :=
    (levels_size_le hell he).trans (hpow.trans ((height_128_le hH hbig).trans
      (hw.trans (Nat.le_mul_of_pos_right W (by omega)))))
  calc
    _ ≤ W*ell + ∑ _v ∈ regular n m W H ell, 34*ell := by
      refine Nat.add_le_add ht (sum_le_sum fun v hv => ?_)
      have := bucketExp_le hell he hv
      omega
    _ ≤ W*ell + 2*W*(34*ell) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (regular_card_le n H ell hw)) _
    _ = _ := by ring

end BSV2.Boundary
