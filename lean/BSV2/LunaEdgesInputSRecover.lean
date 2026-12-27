import BSV2.LunaEdgesInputSPrepare

/-! The correction program with its resolution read from the input. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
open Recovery (Space)

def enter (b : ℕ) (c : Cmd) :=
  startAll (.call Recovery.boardArgs (.seq (Recovery.recover b) c))

def Executes (b : ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, Resolution n S → Smooth n (parameter n) ∧
    ∀ B, (n+2)^50 ≤ B → ∃ z : Space n b S B,
    ∀ (F G : ℕ → ZMod b) (m s : Mem), Inputs n F G m → ∀ c : Cmd,
    ∃ u, Keeps (scratch n) (Recovery.block n 14-scratch n) m u ∧
      Inputs n F G u ∧ Recovery.Finished u z.labels F G ∧
      ∀ w t, Cmd.Runs u (context (push s S) 0 n S) B t w c →
        Cmd.Runs m (frame s [n,S]) B (Recovery.elapsed n S+t) w (enter b c)

theorem executes [NeZero b] (hb : 2 ≤ b) : Executes b := by
  filter_upwards [prepares_ok, ell_to_top.eventually (eventually_ge_atTop 256),
    H_to_top.eventually (eventually_ge_atTop b)] with n hn he hh
  intro S hr
  obtain ⟨hp,hp'⟩ := hn S hr
  refine ⟨hp,fun B hw => ?_⟩
  let z := Recovery.space_of hr (show Bundle.Large n b from ⟨he,hb,hh⟩) hw
  refine ⟨z,fun F G m s hi c => ?_⟩
  obtain ⟨v,hv,hv',V⟩ := hp' m s B hw (.call Recovery.boardArgs (.seq (Recovery.recover b) c))
  have hf := input_frame hi hv
  obtain ⟨u,U,hu,hu'⟩ := z.recover_ok hf hv' (done (push s S) 0 n S)
  refine ⟨u,?_,hu.raw hf,hu',fun w t hc => ?_⟩
  · have h₀ := Recovery.before_scratch n
    have h₁ := Recovery.block_mono n (by decide : 0≤14)
    have h₂ := (Recovery.origin n).trans (Preparation.limit_eq _ _)
    unfold Recovery.Area at hu
    exact (hv.subset le_rfl (by omega)).trans (hu.subset h₀ (by omega))
  · have R := z.board_call (saved (push s S) 0 n) (Cmd.seq_ok U hc)
    exact (V w _ R).mono (by unfold Recovery.elapsed; omega)

end BSV2.RAM.AtResolution
