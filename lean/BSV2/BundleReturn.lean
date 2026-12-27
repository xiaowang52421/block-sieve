import BSV2.BundleRoots

/-! Identifying all fields produced by one local convolution. One
distinguished field gives the ordinary Dirichlet coefficient at v. -/
namespace BSV2.Bundle
open Finset Mixed Boundary BlockSieve.Digits ArithmeticFunction
variable {n b v k t : ℕ}

def out (n v : ℕ) (F G : ℕ → ZMod b) (k : ℕ) :=
  outWord n v (front n v) (suffixPart n v) F G (root n v k)

def credit (n v : ℕ) (F G : ℕ → ZMod b) (k t : ℕ) :=
  Node.back b n v (out n v F G k) (backNode n v k) t

def contribution (v : ℕ) (F G : ℕ → ZMod b) (t : ℕ) :=
  if t ∈ v.divisors then dirMul F G (v/t) else 0

theorem out_eq (o : Ordinary n v) (hk : k<rootCount n v) (F G : ℕ → ZMod b) :
    out n v F G k =
      RAM.chunkOut (base n) (span n (front n v)) b (productRows n v (front n v) F G)
        (complement n v k) (cardFactors (root n v (complement n v k))) := by
  rw [out,outWord,← root_complement o.pos hk,root_index o.pos (complement_lt hk)]

theorem credit_eq [NeZero b] (l : Large n b) (o : Ordinary n v) (hk : k<rootCount n v)
    (F G : ℕ → ZMod b) (t : ℕ) :
    credit n v F G k t =
      ∑ d ∈ (front n v).divisors, if root n v k*d=t then dirMul F G (v/(root n v k*d)) else 0 := by
  simp only [credit,Node.back,backNode,pow_zero,Nat.div_one,returns]
  refine sum_congr rfl fun d hd => ?_
  rw [show readBack b n (part v (cutRank n v)) d (out n v F G k) = _ from
    (front_cut n o.pos).field l o F G hd (root_mem o.pos hk)]

theorem credit_sum [NeZero b] (l : Large n b) (o : Ordinary n v)
    (F G : ℕ → ZMod b) (t : ℕ) :
    ∑ k ∈ range (rootCount n v), credit n v F G k t = contribution v F G t := by
  let g := fun d => if d=t then dirMul F G (v/d) else 0
  calc
    _ = ∑ k ∈ range (rootCount n v), ∑ d ∈ (front n v).divisors, g (root n v k*d) :=
      sum_congr rfl fun _ hk => credit_eq l o (mem_range.mp hk) F G t
    _ = ∑ c ∈ (suffixPart n v).divisors, ∑ d ∈ (front n v).divisors, g (c*d) :=
      root_sum n o.pos (fun c => ∑ d ∈ (front n v).divisors, g (c*d))
    _ = ∑ d ∈ v.divisors, g d := ((front_cut n o.pos).sum g).symm
    _ = _ := sum_ite_eq' _ _ (fun d => dirMul F G (v/d))

theorem root_zero (n v : ℕ) : root n v 0 = 1 := by
  have hh (xs : Axes) : value xs 0 = 1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rcases x with ⟨p,r⟩; simp [value,ih]
  exact hh _

theorem single [NeZero b] (l : Large n b) (o : Ordinary n v) (F G : ℕ → ZMod b) :
    readBack b n (front n v) 1 (out n v F G 0) = dirMul F G v := by
  have h := front_cut n o.pos
  rw [out,root_zero,h.field l o F G (Nat.one_mem_divisors.mpr h.left.ne')
    (Nat.one_mem_divisors.mpr h.right.ne'),Nat.mul_one,Nat.div_one]

end BSV2.Bundle
