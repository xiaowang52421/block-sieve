import BSV2.LunaEdgesInputSPrefix

/-! Reuse the factor preparation with a supplied resolution. -/
namespace BSV2.RAM.AtResolution
open Cost Filter Expr
variable {n S b B : ℕ} [NeZero b]

def startAll (c : Cmd) := code (Preparation.openArrays (.seq Preparation.segments c))

def Prepares :=
  ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, Resolution n S → Smooth n (parameter n) ∧
    ∀ (m s : Mem) (B : ℕ), (n+2)^50 ≤ B → ∀ c : Cmd,
      ∃ v, Keeps (scratch n) (Preparation.amount n) m v ∧ Preparation.Ready v (scratch n) n S ∧
        ∀ w t, Cmd.Runs v (done (push s S) 0 n S) B t w c →
          Cmd.Runs m (frame s [n,S]) B (Preparation.budget n S+t) w (startAll c)

theorem prepares_ok : Prepares := by
  filter_upwards [initialize_ok, H_to_top.eventually (eventually_ge_atTop 2048)] with n hn hh
  intro S hr
  obtain ⟨hp,hinit⟩ := hn S hr
  refine ⟨hp,fun m s B hw c => ?_⟩
  obtain ⟨u,hk,hg,hpre⟩ := hinit m s B hw
  have hS := hr.1
  obtain ⟨v,hf,hg',hpost⟩ := Preparation.arrays_ok (saved (push s S) 0 n) hg hh
    (by omega) hr.2.1 (scratch_room hw).2.1 (Preparation.finish_room hw) c
  refine ⟨v,hk.adjacent hf,hg',fun w t hc => ?_⟩
  have hb := Preparation.budget_ok hr
  unfold Preparation.totalCost at hb
  exact (hpre _ _ _ (hpost w t hc)).mono (by omega)

end BSV2.RAM.AtResolution
