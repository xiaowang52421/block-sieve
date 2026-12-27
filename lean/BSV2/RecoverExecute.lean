import BSV2.RecoverBoard

/-! The executable prefix up to the hand-off to the main convolution.
No prepared input or advice is supplied to the caller. -/
namespace BSV2.RAM.Recovery
open Expr Cost Filter
variable {n b S B : ℕ} {a : ℕ → ℕ} {e : Expr} {m : Mem} {F G : ℕ → ZMod b}

def enter (e : Expr) (b : ℕ) (c : Cmd) :=
  Preparation.startAll e (.call boardArgs (.seq (recover b) c))
def elapsed (n S : ℕ) := Preparation.budget n S+loading n+duration n S
def context (s : Mem) (a : ℕ → ℕ) (n : ℕ) :=
  board (Preparation.doneRegs s a n) n (resolution a n)

def Executes (a : ℕ → ℕ) (e : Expr) (b : ℕ) :=
  ∀ᶠ n in atTop, Smooth n (parameter n) ∧ Resolution n (resolution a n) ∧
    ∀ B, (n+2)^50 ≤ B → ∃ z : Space n b (resolution a n) B,
    ∀ (F G : ℕ → ZMod b) (m s : Mem), Inputs n F G m → ∀ c : Cmd,
    ∃ u, Keeps (scratch n) (block n 14-scratch n) m u ∧
      Inputs n F G u ∧ Finished u z.labels F G ∧
      ∀ w t, Cmd.Runs u (context s a n) B t w c →
        Cmd.Runs m (push s n) B (elapsed n (resolution a n)+t) w (enter e b c)

theorem space_of (hr : Resolution n S) (h : Bundle.Large n b) (hw : (n+2)^50 ≤ B) :
    Space n b S B :=
  ⟨⟨h,(Nat.pow_le_pow_right (by omega) (by decide : 6≤50)).trans hw⟩,
    hr.1,hr.2.1,blocks_fit hw⟩

theorem executes [NeZero b] (hb : 2≤b) (h : Denominator a e) : Executes a e b := by
  filter_upwards [Preparation.executes h,ell_to_top.eventually (eventually_ge_atTop 256),
    H_to_top.eventually (eventually_ge_atTop b)] with n hn he hh
  obtain ⟨hp,hr,hp'⟩ := hn
  refine ⟨hp,hr,fun B hw => ?_⟩
  let z := space_of hr (show Bundle.Large n b from ⟨he,hb,hh⟩) hw
  refine ⟨z,fun F G m s hi c => ?_⟩
  obtain ⟨v,hv,hv',V⟩ := hp' m s B hw (.call boardArgs (.seq (recover b) c))
  have hf := input_frame hi hv
  obtain ⟨u,U,hu,hu'⟩ := z.recover_ok hf hv' (Preparation.doneRegs s a n)
  refine ⟨u,?_,hu.raw hf,hu',fun w t hc => ?_⟩
  · have h₀ := before_scratch n
    have h₁ := block_mono n (by decide : 0≤14)
    have h₂ := (origin n).trans (Preparation.limit_eq _ _)
    unfold Area at hu
    exact (hv.subset le_rfl (by omega)).trans (hu.subset h₀ (by omega))
  · have R := z.board_call (Preparation.saved s a n) (Cmd.seq_ok U hc)
    exact (V w _ R).mono (by unfold elapsed; omega)

end BSV2.RAM.Recovery
