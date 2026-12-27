import BSV2.ShearSource
import BSV2.AppendixBankMeasure

namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open BSV2 RAM Tensor Cost Supply Filter
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
noncomputable section

def prepTime (K : ℕ) := 8*K+100+duration U.factor K U.degree

theorem sizes (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S →
      U.prepTime (width n S)*H n^r ≤ S ∧
      (1+U.bankWords (width n S))*H n^r ≤ S ∧
      3*size U.factor (width n S) ≤ S := by
  filter_upwards [large_eventually,
    ell_to_top.eventually (eventually_ge_atTop (max U.factor (2*U.degree+20+r)))] with n hn he
  intro S hs
  let h := hn S hs
  let K := width n S
  let V := limit (ell n) S
  let T := V * H n^(2*U.degree+15)
  have hv : U.factor ≤ H n := (le_max_left ..).trans (he.trans h.high)
  have hk : K+1 ≤ H n := h.top_le
  have hV : 0 < V := h.limit_pos
  have hH : 100 ≤ H n := h.height
  have hpow : 0 < H n^(2*U.degree+15) := by positivity
  have hT : H n ≤ T := by
    dsimp [T]
    exact (Nat.le_self_pow (by omega : 2*U.degree+15 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ hV)
  have hd : steps U.factor K U.degree ≤ T :=
    (height_steps U.degree hv hk hH h.pow_le).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (H_pos _) (by omega)))
  have hsz : size U.factor K ≤ T :=
    (height_size hv hk hH h.pow_le).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (H_pos _) (by omega)))
  have hbig : U.prepTime K ≤ T*H n^3 := by
    have h₁ : (K+1)*(steps U.factor K U.degree+41) ≤ H n*(2*T) :=
      Nat.mul_le_mul hk (by omega)
    have h₂ : H n*(2*T) ≤ T*H n^2 := by
      calc
        _ = T*(2*H n) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
    have h₃ : 8*K+105 ≤ T*H n^2 := by
      have hh : H n ≤ T := hT
      have hh' : 100*T ≤ T*H n^2 := by
        simpa only [mul_comm] using (Nat.mul_le_mul_left T (show 100 ≤ H n^2 by nlinarith))
      omega
    have hh : 2*(T*H n^2) ≤ T*H n^3 := by
      calc
        _ = T*(H n^2*2) := by ring
        _ ≤ T*(H n^2*H n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring
    unfold prepTime duration
    omega
  have hw : 1+U.bankWords K ≤ T*H n^3 := by
    unfold bankWords
    have hh : 1+size U.factor K+steps U.factor K U.degree ≤ 3*T := by omega
    have hh' : 3*T ≤ T*H n^3 := by
      rw [mul_comm 3 T]
      exact Nat.mul_le_mul_left _ ((by decide : 3 ≤ 100).trans
        ((hH.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))))
    omega
  have hlim : T*H n^3*H n^r ≤ S := by
    dsimp [T,V]
    rw [mul_assoc,← pow_add,mul_assoc,← pow_add]
    apply absorb (e:=0) (by simp) 
    omega
  exact ⟨(Nat.mul_le_mul_right _ hbig).trans hlim,
    (Nat.mul_le_mul_right _ hw).trans hlim,
    (show 3*size U.factor K ≤ T*H n^3 by
      have : 3*T ≤ T*H n^3 := by
        rw [mul_comm 3 T]
        exact Nat.mul_le_mul_left _ ((by decide : 3 ≤ 100).trans
          (hH.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)))
      exact (Nat.mul_le_mul_left _ hsz).trans this).trans
        ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos n))).trans hlim)⟩

end
end BSV2.Appendix.Gen.Emit.Bank.UniformShear
