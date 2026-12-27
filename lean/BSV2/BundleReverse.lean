import BSV2.BundleDrain

/-! A single global reverse scan sends all posted packets back to the
small indices. The output digit is already a canonical residue. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle
open BSV2.Bundle renaming limit → packetLimit
variable {n b d a f B : ℕ} {m : Mem}

def drain : Cmd := scan true drainCell

def Output (w : Mem) (n a : ℕ) (F : ℕ → ZMod b) :=
  ∀ t ∈ initial n.sqrt, w (location a n t 0)%base n = (F t).val

theorem drain_ok [NeZero b] (s : Mem) (h : Space n b d a f B)
    (hp : Factors.Complete m d n 0 n.sqrt) (he : f+packetLimit n ≤ a)
    (hf : reducer n b f m) (ha : Account b n a m) :
    ∃ w, Cmd.Runs m (regs s n d a f) B (scanTime 157 n) w drain ∧
      Keeps a (capacity n) m w ∧ Account b n a w ∧ Cleared n a w ∧
      Output w n a (total b n a m) := by
  let F := total b n a m
  have init : Outer b n a F 0 m := by
    refine ⟨ha,rfl,fun u j hu _ he => ?_⟩
    exact False.elim ((Nat.not_lt_of_ge (mem_initial.mp hu.1).2) he)
  have step (v : ℕ) (hv : v ∈ initial n.sqrt) (z r : ℕ) (hr : r < degree v+1)
      (w : Mem) (hk : Keeps a (capacity n) m w) (hw : Inner b n a F v r w) :
      ∃ u, Cmd.Runs w (rowRegs (regs s n d a f) d n z v r (order true (degree v+1) r-1))
        B 157 u drainCell ∧ Keeps a (capacity n) w u ∧ Inner b n a F v (r+1) u := by
    have H := Preparation.complete_left hp (Nat.sqrt_le_self _) hk h.factors
    have hc := cursor h (v:=v) (i:=degree v-r) ⟨hv,Nat.sub_le ..⟩ H s z r
    have eq : order true (degree v+1) r-1 = degree v-r := by
      simp only [order,↓reduceIte]; omega
    rw [eq]
    unfold Inner
    rw [← Nat.sub_sub]
    exact drain_cell hc he H (ArrayAt.left hf hk he) hw
  obtain ⟨w,hc,hk,hw,ht,hz⟩ := scan_ok h.large (h.walk s) true hp (Outer b n a F)
    (Inner b n a F) init (fun _ _ _ h => h.enter) (fun _ h _ q => q.leave h) step
  have hz' : Cleared n a w := fun u j hu hj => hz u j hu hj (by simpa using hu.pos)
  refine ⟨w,hc,hk,hw,hz',?_⟩
  change Output w n a F
  rw [← ht]
  intro t ht'
  have hb := (hw t 0 ⟨ht',Nat.zero_le _⟩).2 0
  rw [Radix.at_zero] at hb
  rw [total_done hz' b ht',ZMod.val_natCast,Nat.mod_eq_of_lt hb]

end BSV2.RAM.Prefix
