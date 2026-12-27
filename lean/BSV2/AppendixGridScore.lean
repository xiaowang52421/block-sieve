import BSV2.AppendixGridRates

/-! Integer hit scores can be tested using only nonnegative words.
Adding one at each axis makes singleton letters contribute one. The
threshold is tested on the positive part, avoiding square roots. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
open Expr
variable {o : ℕ} {x y : Address I}
variable {T : Pairs I} {J : Finset (Fin G)} {l : ℕ}
namespace Score

def signs (T : Pairs I) : ∀ i, I i → ℤ := (pairPlan T).w

theorem centered (T : Pairs I) : Balanced (signs T) := pair_balanced T rfl

def shifted (d a : ℕ) := if d=0 then 1 else if a=0 then 0 else 2

theorem shifted_cast (d a : ℕ) : (shifted d a:ℤ) = scoreBit d a + 1 := by
  unfold shifted scoreBit
  split_ifs <;> decide

def item (T : Pairs I) (x : Address I) (i : Fin G) :=
  shifted ((T i).dim ((T i).split (x i)).1) (digit (T i) ((T i).split (x i)))

def totalScore (T : Pairs I) (x : Address I) := ∑ i, item T x i

omit [∀ i, Fintype (I i)] in
theorem bound (T : Pairs I) (x : Address I) : totalScore T x ≤ 2*G := by
  calc
    _ ≤ ∑ _i : Fin G, 2 := by
      apply sum_le_sum
      intro i _
      unfold item shifted
      split_ifs <;> decide
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm]

omit [∀ i, Fintype (I i)] in
theorem cast_eq (T : Pairs I) (x : Address I) :
    (totalScore T x:ℤ) = score (signs T) univ x + G := by
  simp only [totalScore,Nat.cast_sum,item,shifted_cast,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  rfl

theorem restrict_eq (T : Pairs I) (J : Finset (Fin G)) (x : Address I) :
    score (signs (SparseCount.restrict T J)) univ x = score (signs T) J x := by
  have he (i : Fin G) :
      signs (SparseCount.restrict T J) i (x i) = if i ∈ J then signs T i (x i) else 0 := by
    by_cases hi : i ∈ J
    · simp only [signs,pairPlan,SparseCount.restrict,hi,ite_true]
    · simp only [signs,pairPlan,SparseCount.restrict,hi,ite_false]
      rfl
  simp only [score,he,← sum_filter]
  simp

def threshold (l d : ℕ) := 4096*d*l
def amount (T : Pairs I) (x : Address I) := totalScore T x-G

omit [∀ i, Fintype (I i)] in
theorem amount_le (T : Pairs I) (x : Address I) : amount T x ≤ G := by
  have := bound T x
  unfold amount
  omega

theorem test_iff (T : Pairs I) (J : Finset (Fin G)) (l : ℕ) (x : Address I) :
    threshold l J.card < amount (SparseCount.restrict T J) x *
      amount (SparseCount.restrict T J) x ↔ x ∈ hits (signs T) J l := by
  have hs := cast_eq (SparseCount.restrict T J) x
  rw [restrict_eq] at hs
  rw [hits,above,mem_filter,← Nat.sqrt_lt]
  simp only [mem_univ,true_and]
  change line l J.card < totalScore (SparseCount.restrict T J) x-G ↔ _
  omega

end Score
end BSV2.Appendix.Gen.Emit.Grid
