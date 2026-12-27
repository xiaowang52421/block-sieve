import BSV2.LunaReachGridLayout
import BSV2.LunaMovesFiniteResult

/-! A single word-size exponent bounds the scratch endpoint for every
actual input, including inputs with the smallest admissible dimension. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem tempAt_polynomial :
    ∃ c : ℕ, ∀ z : WideJob p d b, tempAt z ≤ (z.val.n+2)^c := by
  let Γ := (frame p d b).pull (Subtype.val : WideJob p d b → Job p d b)
  have t : Live (frame p d b) Γ (fun z : WideJob p d b => z.val) :=
    ((frame p d b).restrict (Subtype.val : WideJob p d b → Job p d b)).live
  exact (tempAt_frozen (u:=id) t).num.wide

theorem tempAt_wordSize :
    ∃ c : ℕ, 0 < c ∧ ∀ z : WideJob p d b, tempAt z < wordSize z.val.n c := by
  obtain ⟨c,hc⟩ := tempAt_polynomial (p:=p) (d:=d) (b:=b)
  refine ⟨c+1,by omega,fun z => ?_⟩
  exact ((hc z).trans (Nat.pow_le_pow_right (by omega : 0 < z.val.n+2)
    (Nat.le_succ c))).trans_lt (word_fits z.val.n (by omega : 0 < c+1))

end
end BSV2.RAM.GridRun.Job.WideJob
