import BSV2.RecoverQuery

/-! The final pass has a fixed cost per quotient. -/
namespace BSV2.RAM.Recovery
open Expr Cost Filter
open Prefix (Input)
variable {n b S B d : ℕ} {m : Mem} {L : Labels n S} {f g F G : ℕ → ZMod b}

def output (b : ℕ) := route [1,0,17,18,19] (emit (ask b))
def outputTime (n : ℕ) := 19+45*slots n

theorem Space.output_ok [NeZero b] (z : Space n b S B) (s : Mem)
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g))
    (hm : Columns m z.labels F G) :
    ∃ w, Cmd.Runs m (board s n S) B (outputTime n) w (output b) ∧
      Holds n 2 (pref (dirMul f g)) w := by
  let r := board s n S
  obtain ⟨w,W,_,hw⟩ := emit_range z.toScale.tables (sources r n)
    (fun v => Columns v z.labels F G) hm (fun _ h _ hi => h.stable hi)
    (pref (dirMul f g)) (fun _ hi _ h => z.ask_ok _ hf hg h hi)
  have R := (z.board_bound s).call [1,0,17,18,19] (by decide) W
  exact ⟨w,R.mono (by unfold outputTime; simp; omega),hw⟩

theorem time_small (n : ℕ) : outputTime n ≤ 19+90*n.sqrt := by
  have := slots_le n
  unfold outputTime
  omega

theorem context_scalars (s : Mem) (a : ℕ → ℕ) (n : ℕ) :
    context s a n 27 = width n (resolution a n) ∧ context s a n 32 = scratch n ∧
    context s a n 39 = a n ∧ context s a n 43 = parameter n := ⟨rfl,rfl,rfl,rfl⟩

end BSV2.RAM.Recovery
