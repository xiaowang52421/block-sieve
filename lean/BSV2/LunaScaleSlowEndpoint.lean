import BSV2.LunaSectionSlowEndpoint
import BSV2.LunaScaleSlowPow

/-! The same uniform RAM program has an asymptotically diverging height power. -/
namespace BSV2.RAM.Main
open Job Cost Filter Appendix.Gen Appendix.Gen.Emit

noncomputable section

theorem slow_word_ram_height {b : ℕ} (hb : 2 ≤ b) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd) (j : ℕ → ℕ) (e : Expr),
      CorrectWithin b c T q ∧ Tendsto j atTop atTop ∧
      Denominator (fun n => 2*j n) e ∧ Budgeted (fun n => 2*j n) k T ∧
      Tendsto (fun n => (H n : ℝ)^((1:ℝ)/(2*(j n:ℝ)))) atTop atTop ∧
      (∀ᶠ n in atTop, 2^(j n) ≤ ell n) ∧
      (∀ᶠ n in atTop, j n ≤ Nat.log 2 (ell n)) := by
  obtain ⟨c,k,T,q,j,e,hc,hj,he,ht,hp,hl⟩ := slow_word_ram hb
  exact ⟨c,k,T,q,j,e,hc,hj,he,ht,
    height_rpow_slow_pow j (hj.eventually (eventually_ge_atTop 1)) hp,hp,hl⟩

end
end BSV2.RAM.Main
