import BSV2.LunaMovesRationalProgram
import BSV2.LunaEdgesFiniteMain

/-! The balanced selector and the supplied program have a single fixed
word exponent and program for every input size and both quotient tables. -/
namespace BSV2.RAM.Rational
open Cost BSV2.RAM.AtResolution Filter Real
noncomputable section

theorem balanced_bound {a d b c k : ℕ} {T : ℕ → ℕ → ℕ} {q : Cmd}
    (hd : 0<d) (ha : 4*a≤d) (h : PaperSolves b c T q)
    (ht : PaperBudget (1/2+2*((a:ℝ)/d)) k T) :
    ∃ D : ℕ, TablesWithin b (c+d+4) (time a d T) (program a d q) ∧
      ∀ᶠ n : ℕ in atTop, (time a d T n:ℝ) ≤
        (D:ℝ)*(n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d)*(ell n:ℝ)^k := by
  obtain ⟨C,hC⟩ := ht.terms
  have hC' : ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
      (T n S:ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((S:ℝ)*(H n:ℝ)^(1/2+2*((a:ℝ)/d)-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k) := by
    simpa only [show (1:ℝ)/2+2*((a:ℝ)/d)-1/2 = (1/2+2*((a:ℝ)/d))-1/2 by rfl] using hC
  have hT := paperTime_balanced hd ha hC'
  refine ⟨420+13*C,tables_ok hd ha h,?_⟩
  filter_upwards [hT,eventually_ge_atTop 1] with n hn hn'
  have hs : (1:ℝ) ≤ n.sqrt := by exact_mod_cast (Nat.sqrt_pos.mpr (by omega : 0<n))
  have hp : (1:ℝ) ≤ (H n:ℝ)^((a:ℝ)/d) :=
    Real.one_le_rpow (one_height n) (by positivity)
  have he : (1:ℝ) ≤ (ell n:ℝ)^k := one_le_pow₀ (by exact_mod_cast ell_pos n)
  let A := (n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d)*(ell n:ℝ)^k
  have hA : (n.sqrt:ℝ) ≤ A :=
    (le_mul_of_one_le_right (by positivity) hp).trans
      (le_mul_of_one_le_right (by positivity) he)
  have hcost : (210:ℝ)*((n.sqrt:ℝ)+1) ≤ 420*A := by linarith
  have ht' : (T n (balanced n a d):ℝ) ≤ (↑(13*C):ℝ)*A := by
    simpa only [A, mul_assoc] using hn
  calc
    (time a d T n:ℝ) = 210*((n.sqrt:ℝ)+1)+(T n (balanced n a d):ℝ) := by
      simp only [time, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    _ ≤ 420*A + (↑(13*C):ℝ)*A := add_le_add hcost ht'
    _ = _ := by dsimp [A]; push_cast; ring

theorem finite_balanced_bound {a d b c k : ℕ} [NeZero b]
    {T : ℕ → ℕ → ℕ} {q : Cmd} (hd : 0<d) (ha : 4*a≤d)
    (h : PaperSolves b c T q) (ht : PaperBudget (1/2+2*((a:ℝ)/d)) k T) :
    ∃ (K D : ℕ), FiniteTables b K (time a d T) (program a d q) ∧
      ∀ᶠ n : ℕ in atTop, (time a d T n:ℝ) ≤
        (D:ℝ)*(n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d)*(ell n:ℝ)^k := by
  obtain ⟨D,hq,hT⟩ := balanced_bound hd ha h ht
  exact ⟨_,D,tablesWithin_finiteTables hq,hT⟩

end
end BSV2.RAM.Rational

