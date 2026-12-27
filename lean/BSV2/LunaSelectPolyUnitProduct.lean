import BSV2.LunaSelectPolyUnitBase

/-! The prime-power multiplication table on the primitive word machine. -/
namespace BSV2.Appendix.Product.Tape.Physical
open BSV2.RAM BSV2.RAM.Machine BSV2.RAM.Machine.UnitStep ShortCost

theorem short_multiply {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ∃ (q : Cmd) (a K R : ℕ), a+p^(d+1)+1 ≤ K ∧ Fixed K R (compile q) ∧
      ∀ u : ℕ, ∃ m, Output (compile q) K R u [u] (160*((u+2)^a)) m ∧
        let P := reconstructedPlan (b:=p^(d+1)) m
        P.Correct u ∧ Bilinear (R:=ZMod (p^(d+1))) (linearProduct u) P.cost ∧
          P.cost ≤ 2^67*u*(bits u)^34 := by
  obtain ⟨q,a,hq⟩ := Tape.short_multiply hp d
  obtain ⟨K,R,hK,hf,run⟩ := standalone q (a+p^(d+1)+1)
  refine ⟨q,a,K,R,hK,hf,fun u => ?_⟩
  obtain ⟨m,hm,hc,hh,hg⟩ := hq u
  have hb : (u+2)^a ≤ wordSize u (a+p^(d+1)+1)-1 := by
    have h := peak_fits u 0 a (a+p^(d+1)+1) (by omega)
    simp only [Nat.add_zero] at h
    omega
  have hr : Cmd.Runs 0 (frame 0 [u]) (wordSize u (a+p^(d+1)+1)-1)
      ((u+2)^a) m q := hm.expand hb
  exact ⟨m,run u [u] _ m (by simp) (by simp) hr,hc,hh,hg⟩

end BSV2.Appendix.Product.Tape.Physical
