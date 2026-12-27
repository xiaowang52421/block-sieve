import BSV2.APRSharp

/-! Descend each nonprincipal character to its primitive conductor and
charge the resulting distinct primitive characters to the divisor bills. -/
namespace BSV2.Primes
open Finset DirichletCharacter
noncomputable section
open scoped Classical

private def downIndex {W : ℕ} (χ : Char W) : Σ c : ℕ, Char c :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

private def upIndex (W : ℕ) (s : Σ c : ℕ, Char c) : Char W :=
  if h : s.1 ∣ W then changeLevel h s.2 else 1

private theorem up_down {W : ℕ} (χ : Char W) : upIndex W (downIndex χ) = χ := by
  simp only [upIndex, downIndex, χ.conductor_dvd_level, ↓reduceDIte]
  exact changeLevel_primitiveCharacter χ

private theorem down_mem {W : ℕ} [NeZero W] {χ : Char W}
    (hχ : χ ∈ nonprincipal W) : downIndex χ ∈ W.divisors.sigma primary := by
  have hn : χ ≠ 1 := (mem_erase.mp hχ).1
  have hp : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hn
    rw [← changeLevel_primitiveCharacter χ, h, changeLevel_one]
  apply mem_sigma.mpr
  exact ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne W⟩,
    mem_filter.mpr ⟨mem_erase.mpr ⟨hp, mem_univ _⟩, χ.primitiveCharacter_isPrimitive⟩⟩

theorem primitive_sum_le (X W : ℕ) [NeZero W] :
    (∑ χ ∈ nonprincipal W, plusTwist X χ.primitiveCharacter) ≤
      ∑ c ∈ W.divisors, bill X c := by
  have hs : Set.InjOn (downIndex (W:=W)) (nonprincipal W) := by
    intro χ _ ψ _ he
    exact (up_down χ).symm.trans ((congrArg (upIndex W) he).trans (up_down ψ))
  have ht : (∑ χ ∈ nonprincipal W, plusTwist X χ.primitiveCharacter) ≤
      ∑ s ∈ W.divisors.sigma primary, plusTwist X s.2 := by
    apply sum_le_sum_of_injOn (downIndex (W:=W)) hs
    · intro s h
      obtain ⟨χ,hχ,rfl⟩ := mem_image.mp h
      exact down_mem hχ
    · intro χ hχ
      exact le_rfl
    · intro s hs _
      exact plusTwist_nonneg ..
  simpa only [sum_sigma, bill] using ht

theorem overrun_le_of_change (X W : ℕ) [NeZero W] {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ (c : ℕ) [NeZero c] (hc : c ∣ W) (χ : Char c),
      plusTwist X (changeLevel hc χ) ≤ plusTwist X χ + E) :
    overrun X W ≤ (∑ c ∈ W.divisors, bill X c) + (W:ℝ)*E := by
  have hh (χ : Char W) : plusTwist X χ ≤ plusTwist X χ.primitiveCharacter + E := by
    let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    simpa only [changeLevel_primitiveCharacter] using
      h χ.conductor χ.conductor_dvd_level χ.primitiveCharacter
  calc
    overrun X W ≤ ∑ χ ∈ nonprincipal W, (plusTwist X χ.primitiveCharacter + E) :=
      sum_le_sum fun χ _ => hh χ
    _ = (∑ χ ∈ nonprincipal W, plusTwist X χ.primitiveCharacter) +
        ((nonprincipal W).card : ℝ)*E := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (primitive_sum_le X W)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr nonprincipal_card) hE)

end
end BSV2.Primes

