import BSV2.LunaSectionGridInputNumbers

/-! Passage from the logarithmic hypotheses of the tensor bound to the
integer envelopes used by the RAM. Natural logarithms suffice throughout. -/
namespace BSV2.RAM.GridRun.Input
open Cost Filter
noncomputable section
variable {p d : ℕ}

private theorem le_pow_two_of_log {m a : ℕ}
    (h : Real.log (m:ℝ) ≤ (a:ℝ)*Real.log 2) : m ≤ 2^a := by
  by_cases hm : m = 0
  · simp [hm]
  have hr : (m:ℝ) ≤ (2:ℝ)^a :=
    (Real.log_le_log_iff (by exact_mod_cast (Nat.pos_of_ne_zero hm))
      (by positivity)).mp (by rw [Real.log_pow]; exact h)
  exact_mod_cast hr

/-- The structural fields describe the actual padded input. The three
logarithmic bounds and the local alphabet and program bounds describe its
numerical parameters. -/
structure RealBounds (K : ℝ) (k L : ℕ) (x : Input p d) : Prop where
  volume : Real.log (x.N:ℝ) ≤ K * (H x.n:ℝ)
  groups : Real.log (x.r:ℝ) ≤ K * (ell x.n:ℝ)^k
  budget : Real.log ((x.U:ℝ)+1) + Real.log ((L:ℝ)+1) ≤
    K * (ell x.n:ℝ) * Real.log ((ell x.n:ℝ)+1)
  many : 2^(ell x.n ^ 8) ≤ x.r
  pad : ∃ j, x.G = 2^j
  axes : x.G ≤ 2*H x.n
  arity : ∀ i, Fintype.card (x.I i) ≤ x.F
  stride : x.F ≤ x.N
  alphabet : x.F ≤ (L+2)^k
  program : x.ticks ≤ ell x.n ^ k
  nonempty : 0 < x.ticks
  height : x.h ≤ H x.n
  support : x.support.card*2^x.h ≤ x.N

/-- One exponent works uniformly for every input in the family. -/
theorem real_paper_bounds (K : ℝ) (k : ℕ) (hK : 0 ≤ K) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (x : Input p d) (L : ℕ),
      x.n = n → RealBounds K k L x → PaperBounds A L x := by
  have h2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_gt (K / Real.log 2)
  have hB' : K ≤ (B:ℝ)*Real.log 2 := (div_le_iff₀ h2).mp hB.le
  refine ⟨B+k+1, ?_⟩
  filter_upwards [Cost.ell_to_top.eventually (eventually_ge_atTop B)] with n hn
  intro x L hx s
  subst n
  have hKA : K ≤ ((B+k+1:ℕ):ℝ)*Real.log 2 := hB'.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show B ≤ B+k+1 by omega)) h2.le)
  have hKell : K ≤ (ell x.n:ℝ)*Real.log 2 := hB'.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h2.le)
  have hk : k ≤ B+k+1 := by omega
  refine ⟨?_, ?_, s.many, s.pad, s.axes, s.arity, s.stride, ?_, ?_, ?_,
    s.nonempty, s.height, s.support⟩
  · apply le_pow_two_of_log
    calc
      Real.log (x.N:ℝ) ≤ K * (H x.n:ℝ) := s.volume
      _ ≤ (((B+k+1:ℕ)*H x.n:ℕ):ℝ)*Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hKA (by positivity : (0:ℝ) ≤ (H x.n:ℝ))
        push_cast at this ⊢
        nlinarith only [this]
  · apply le_pow_two_of_log
    calc
      Real.log (x.r:ℝ) ≤ K * (ell x.n:ℝ)^k := s.groups
      _ ≤ ((ell x.n:ℝ)*Real.log 2) * (ell x.n:ℝ)^k :=
        mul_le_mul_of_nonneg_right hKell (by positivity)
      _ = ((ell x.n^(k+1):ℕ):ℝ)*Real.log 2 := by push_cast; rw [pow_succ]; ring
      _ ≤ ((ell x.n^(B+k+1):ℕ):ℝ)*Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ h2.le
        exact_mod_cast (Nat.pow_le_pow_right (ell_pos x.n) (show k+1 ≤ B+k+1 by omega))
  · apply le_pow_two_of_log
    push_cast
    rw [Real.log_mul (by positivity : (x.U:ℝ)+1 ≠ 0) (by positivity : (L:ℝ)+1 ≠ 0)]
    have hKA' : K ≤ ((B:ℝ)+(k:ℝ)+1)*Real.log 2 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hKA
    have hl : Real.log ((ell x.n:ℝ)+1) ≤ (ell x.n:ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<(ell x.n:ℝ)+1)
      linarith
    calc
      Real.log ((x.U:ℝ)+1) + Real.log ((L:ℝ)+1) ≤
          K * (ell x.n:ℝ)*Real.log ((ell x.n:ℝ)+1) := s.budget
      _ ≤ K * (ell x.n:ℝ)*(ell x.n:ℝ) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = K * (ell x.n:ℝ)^2 := by ring
      _ ≤ (((B:ℝ)+(k:ℝ)+1)*Real.log 2)*(ell x.n:ℝ)^2 :=
        mul_le_mul_of_nonneg_right hKA' (by positivity)
      _ = (((B:ℝ)+(k:ℝ)+1)*(ell x.n:ℝ)^2)*Real.log 2 := by ring
  · exact s.alphabet.trans (Nat.pow_le_pow_right (by omega) hk)
  · exact s.program.trans (Nat.pow_le_pow_right (ell_pos _) hk)

theorem real_paper_size (K : ℝ) (k : ℕ) (hK : 0 ≤ K) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (x : Input p d) (L : ℕ),
      x.n = n → RealBounds K k L x → x.Size (A+1) (A+1) := by
  obtain ⟨A, hA⟩ := real_paper_bounds (p:=p) (d:=d) K k hK
  refine ⟨A, ?_⟩
  filter_upwards [hA, paper_size (p:=p) (d:=d) A] with n hn hs
  intro x L hx h
  exact hs x L hx (hn x L hx h)

end
end BSV2.RAM.GridRun.Input