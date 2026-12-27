import BSV2.LunaSpaceMidHeaderRun

namespace BSV2.RAM.Lookup
open Grid Filter Asymptotics

theorem midHeaderTime_little :
    (fun n : ℕ => (midHeaderTime n : ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt : ℝ)) := by
  have h := midSum_little 300 midSize (Eventually.of_forall fun _ => le_rfl)
  have hb : (fun n : ℕ => (midHeaderTime n : ℝ)) =O[atTop]
      (fun n : ℕ => ((300*(midSize n+H n+1) : ℕ) : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with n
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    exact_mod_cast (show midHeaderTime n ≤ 300*(midSize n+H n+1) by
      unfold midHeaderTime
      omega)
  exact hb.trans_isLittleO h

end BSV2.RAM.Lookup
