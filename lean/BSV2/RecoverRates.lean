import BSV2.RecoverExecute

/-! Word-time bound for the whole prefix, including the 4096 calls
for the boundary, both exterior contributions and the other column. -/
namespace BSV2.RAM.Recovery
open Expr Cost Filter Asymptotics Packets
variable {n b S : ℕ} {a : ℕ → ℕ} {e : Expr}

def coefficient := 1000000000+4099*packetFactor
def time (a : ℕ → ℕ) (n : ℕ) := elapsed n (resolution a n)+1

theorem bound (hr : Resolution n S) : elapsed n S+1 ≤ coefficient*width n S*ell n^9 := by
  have hm := width_ge (S:=S) (n:=n) (by have := hr.1; omega) hr.2.1
  have hp : 1 ≤ n.sqrt := by have := hr.1; have := hr.2.1; omega
  have he := ell_pos n
  have h₁ := Nat.le_mul_of_pos_left (ell n) hp
  have h₂ := Nat.le_mul_of_pos_right n.sqrt he
  have h₃ := Nat.mul_le_mul_right (ell n) hm
  have h₄ := Nat.mul_le_mul_left (width n S) (ell_power n (by decide : 1≤9))
  rw [pow_one] at h₄
  unfold elapsed Preparation.budget loading duration stockTime repairsTime wingsTime columnTime
    repeatTime pairTime prepareTime wingTime sweepTime depositTime tablesTime fillTime
    Sweep.duration Prefix.scanTime packetTime coefficient
  linarith only [h₁,h₂,h₃,h₄,hp]

theorem time_budgeted (h : Denominator a e) : Budgeted a 9 (time a) := by
  apply Budgeted.window (h.mono fun _ he => he.1) coefficient
  filter_upwards [Preparation.executes h] with n hn
  exact bound hn.2.1

def Produces (a : ℕ → ℕ) (e : Expr) (b : ℕ) :=
  ∀ᶠ n in atTop, Smooth n (parameter n) ∧ Resolution n (resolution a n) ∧
    ∃ z : Space n b (resolution a n) (2^wordBits n 50-1),
    ∀ (F G : ℕ → ZMod b) (m s : Mem), Inputs n F G m →
    ∃ u, Cmd.Runs m (push s n) (2^wordBits n 50-1) (time a n) u (enter e b .skip) ∧
      Keeps (scratch n) (block n 14-scratch n) m u ∧ Inputs n F G u ∧ Finished u z.labels F G

theorem produces (h : Executes a e b) : Produces a e b := by
  filter_upwards [h] with n hn
  have hw := word_fits n (by decide : 0<50)
  obtain ⟨z,hz⟩ := hn.2.2 (2^wordBits n 50-1) (by omega)
  refine ⟨hn.1,hn.2.1,z,fun F G m s hi => ?_⟩
  obtain ⟨u,hk,hu,hf,hc⟩ := hz F G m s hi .skip
  exact ⟨u,hc u 1 (Trace.good_pay _ (Nat.zero_le _) _),hk,hu,hf⟩

theorem classical_run [NeZero b] (hb : 2≤b) :
    Produces (fun _ => 4) (lit 4) b ∧
    (fun n => (time (fun _ => 4) n:ℝ)) =O[atTop]
      (fun n => target (1/4) n * (ell n:ℝ)^9) :=
  ⟨produces (executes hb quarter_den),(time_budgeted quarter_den).quarter⟩

theorem adaptive_run [NeZero b] (hb : 2≤b) {A : Appendix.Gen.Machines b}
    (D : Appendix.Gen.Suite A) :
    Produces (den D.registry.spent) (adaptive D) b ∧
    ∀ ε : ℝ, 0 < ε → (fun n => (time (den D.registry.spent) n:ℝ)) =o[atTop] goalRate ε :=
  ⟨produces (executes hb (adaptive_den D)),fun _ he =>
    (time_budgeted (adaptive_den D)).subpower (den_to_top _) he⟩

end BSV2.RAM.Recovery
