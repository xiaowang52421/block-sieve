import BSV2.LunaSpaceRationalRange
import BSV2.ResolutionPaper

/-! Convert the two terms of the paper bound at the balanced resolution. -/
namespace BSV2.RAM.AtResolution
open Cost Filter Real
noncomputable section

theorem balanced_terms {n a d : ℕ} (hd : 0<d) (ha : 4*a≤d)
    (hs : Resolution n (balanced n a d)) :
    (balanced n a d:ℝ)*(H n:ℝ)^(2*((a:ℝ)/d)) ≤
      8*(n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d) ∧
    (n:ℝ)/(balanced n a d:ℝ) ≤ 4*(n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d) := by
  have ha' : a≤d := by omega
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hb : (a:ℝ)/d ≤ 1 := (div_le_one hd').2 (by exact_mod_cast ha')
  have h₁ := (balance_finite hs hd ha' (rfl : (a:ℝ)/d = (a:ℝ)/d)).1
  have hg := (group_bounds n hd (rfl : (a:ℝ)/d = (a:ℝ)/d) hb).1
  have hc : (n.sqrt:ℝ) ≤ (groupSize n a d:ℝ)*(balanced n a d:ℝ) := by
    exact_mod_cast (ceil_size n a d).1
  have hp : (0:ℝ)<(balanced n a d:ℝ) := by
    exact_mod_cast (show 0<balanced n a d by have := hs.1; omega)
  have hn : 0<n := Nat.sqrt_pos.mp (by have := hs.1.trans hs.2.1; omega)
  have hn' : (n:ℝ) ≤ 4*(n.sqrt:ℝ)^2 := by exact_mod_cast n_le_four_sq hn
  refine ⟨h₁,(div_le_iff₀ hp).2 ?_⟩
  calc
    (n:ℝ) ≤ 4*(n.sqrt:ℝ)^2 := hn'
    _ = (4*(n.sqrt:ℝ))*(n.sqrt:ℝ) := by ring
    _ ≤ (4*(n.sqrt:ℝ))*((H n:ℝ)^((a:ℝ)/d)*(balanced n a d:ℝ)) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hg hp.le)) (by positivity)
    _ = _ := by ring

theorem paperTime_balanced {a d k C : ℕ} {T : ℕ → ℕ → ℕ} (hd : 0<d) (ha : 4*a≤d)
    (h : ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
      (T n S:ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((S:ℝ)*(H n:ℝ)^(1/2+2*((a:ℝ)/d)-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k)) :
    ∀ᶠ n : ℕ in atTop, (T n (balanced n a d):ℝ) ≤
      (↑(13*C):ℝ)*(n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d)*(ell n:ℝ)^k := by
  filter_upwards [h,resolution_eventually] with n hn hr
  have hs := hr a d hd (by omega)
  have ht := hn _ (paperRange_balanced hd ha n)
  rw [show (1:ℝ)/2+2*((a:ℝ)/d)-1/2 = 2*((a:ℝ)/d) by ring] at ht
  obtain ⟨h₁,h₂⟩ := balanced_terms hd ha hs
  let A := (n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d)
  let E := (ell n:ℝ)^k
  have hA : (n.sqrt:ℝ) ≤ A := by
    exact (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left
        (Real.one_le_rpow (one_height n) (by positivity : (0:ℝ) ≤ (a:ℝ)/d))
        (show (0:ℝ) ≤ n.sqrt by positivity)))
  have hE : (1:ℝ) ≤ E := one_le_pow₀ (by exact_mod_cast ell_pos n)
  have hAE : (n.sqrt:ℝ) ≤ A*E :=
    hA.trans (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ A by dsimp [A]; positivity)))
  have hsum : (balanced n a d:ℝ)*(H n:ℝ)^(2*((a:ℝ)/d)) +
      (n:ℝ)/(balanced n a d:ℝ) ≤ 12*A := by dsimp [A]; linarith
  calc
    _ ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((balanced n a d:ℝ)*(H n:ℝ)^(2*((a:ℝ)/d))+(n:ℝ)/(balanced n a d:ℝ))*E) := ht
    _ ≤ (C:ℝ)*(13*A*E) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ A*E + (12*A)*E := add_le_add hAE (mul_le_mul_of_nonneg_right hsum (by dsimp [E]; positivity))
        _ = _ := by ring
    _ = _ := by dsimp [A,E]; push_cast; ring

theorem PaperBound.balanced {b a d : ℕ} (hd : 0<d) (ha : 4*a≤d)
    (h : PaperBound b (1/2+2*((a:ℝ)/d))) :
    ∃ (c k C : ℕ) (T : ℕ → ℕ → ℕ) (q : Cmd), FinitePaperSolves b c T q ∧
      ∀ᶠ n : ℕ in atTop, (T n (Cost.balanced n a d):ℝ) ≤
        (C:ℝ)*(n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d)*(ell n:ℝ)^k := by
  obtain ⟨c,k,C,T,q,hq,hT⟩ := h
  exact ⟨c,k,13*C,T,q,hq,paperTime_balanced hd ha hT⟩

end
end BSV2.RAM.AtResolution
