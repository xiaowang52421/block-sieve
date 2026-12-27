import BSV2.LunaRateDirectoryCharge

namespace BSV2.Appendix.Gen.Emit.Bank
open RAM.Directory
noncomputable section

theorem directory_budget (d : ℕ) (hd : 8 ≤ d) :
    ∃ D, ∀ v k t,
      Room (virtLimit v k d) (virtWidth v k d) (t+(span v k+1)) (steps v k d)
          (((t+2)*(v+k+2)*2^k)^D) ∧
        span v k+1 ≤ virtLimit v k d ∧ d ≤ (((t+2)*(v+k+2)*2^k)^D) ∧
        block (virtWidth v k d) (t+(span v k+1)) (steps v k d+1) ≤ t+steps v k D ∧
        256+(steps v k d+2*(span v k+1)+3)*RAM.Directory.fee (virtWidth v k d) ≤ steps v k D := by
  refine ⟨3*d+21, fun v k t => ?_⟩
  let u := (t+2)*(v+k+2)*2^k
  have hu : 2 ≤ u := by
    dsimp [u]
    have : 0 < 2^k := by positivity
    exact (by omega : 2 ≤ t+2) |>.trans ((Nat.le_mul_of_pos_right _ (by omega : 0<v+k+2)).trans
      (Nat.le_mul_of_pos_right _ this))
  have ha : v+k+2 ≤ u := by
    dsimp [u]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0<t+2)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hy : 2^k ≤ u := by
    dsimp [u]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have ht : t ≤ u := by
    dsimp [u]
    exact (by omega : t ≤ t+2) |>.trans ((Nat.le_mul_of_pos_right _ (by omega : 0<v+k+2)).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have hD : d ≤ 3*d+21 := by omega
  have hau : (v+k+2)*2^k ≤ u := by
    dsimp [u]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega : 0<t+2))
  have hb : virtLimit v k d ≤ u^(3*d+21) :=
    (Nat.pow_le_pow_left hau _).trans
      (Nat.pow_le_pow_right (by omega : 0 < u) hD)
  have hw : virtWidth v k d+2 ≤ u^(3*d+21) :=
    (directory_width_bound ..).trans ((Nat.pow_le_pow_left ha _).trans
      (Nat.pow_le_pow_right (by omega : 0 < u) (by omega)))
  have hc : steps v k d ≤ u^(3*d+21) := (directory_steps_le_virtLimit v k d (by omega)).trans hb
  have h4 : 4 ≤ u^(3*d+21) :=
    ((by decide : 4 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left hu _)).trans
      (Nat.pow_le_pow_right (by omega : 0 < u) (by omega))
  have hdd : d ≤ u^(3*d+21) :=
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hu _)).trans
      (Nat.pow_le_pow_right (by omega : 0 < u) hD)
  have hcharge := (directory_charge_bound v k d hd).trans (directory_steps_mono v k (by omega : 3*d+19 ≤ 3*d+21))
  have hbl : block (virtWidth v k d) (t+(span v k+1)) (steps v k d+1) ≤
      t+steps v k (3*d+19) :=
    (directory_block_bound ..).trans (Nat.add_le_add_left (directory_charge_bound v k d hd) _)
  have hbuild : t+steps v k (3*d+19) ≤ u^(3*d+21) := by
    have h0 : steps v k (3*d+19) ≤ u^(3*d+20) := by
      calc
        _ = 2^k*(v+k+2)^(3*d+19) := rfl
        _ ≤ u*u^(3*d+19) := Nat.mul_le_mul hy (Nat.pow_le_pow_left ha _)
        _ = _ := by rw [show 3*d+20 = (3*d+19)+1 by omega, pow_succ u (3*d+19)]; exact Nat.mul_comm _ _
    have h1 : u ≤ u^(3*d+20) := Nat.le_self_pow (by omega) _
    calc
      _ ≤ u^(3*d+20)+u^(3*d+20) := Nat.add_le_add (ht.trans h1) h0
      _ ≤ _ := by
        rw [show 3*d+21 = (3*d+20)+1 by omega, pow_succ]
        calc
          _ = u^(3*d+20)*2 := (Nat.mul_two _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ hu
  refine ⟨⟨virtLimit_bits ..,hb,h4,hc,hw,hbl.trans hbuild⟩,
    span_le_virtLimit v k d hd,hdd,?_,hcharge⟩
  exact hbl.trans (Nat.add_le_add_left (directory_steps_mono v k (by omega : 3*d+19 ≤ 3*d+21)) _)

end
end BSV2.Appendix.Gen.Emit.Bank





