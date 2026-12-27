import BSV2.PolyFixedBoundary
import BSV2.RAMTape
import BSV2.PolyFixedOperand

/-! A uniform compiler for simultaneous quotient and remainder by an arbitrary fixed monic polynomial. Only the nontrivial branch needs the coefficients. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X Y : Type}
  {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {U a d i o j W : X → ℕ}

open Poly.Fixed

def GeneratedDivision (b : ℕ) : Prop :=
  ∃ (q : Cmd) (a : ℕ), ∀ (u : ℕ) (F : Polynomial (ZMod b)) (m : Mem),
    F.Monic → (0<F.natDegree → F.natDegree<u → Machine.Raw m 0 (Poly.vector u F)) →
    ∃ w, Cmd.Runs m (RAM.frame 0 [u,F.natDegree]) ((u+2)^a+u+F.natDegree+1)
      (7+(u+2)^a) w q ∧ Keeps u (scratch u) m w ∧ Divides b u F w

theorem generate_division [Nontrivial (ZMod b)] (hl : l=2 ∨ l=3)
    {z : ZMod b} (hz : z*(l:ZMod b)=1) : GeneratedDivision b := by
  obtain ⟨q,a,hq⟩ := regular hl z
  refine ⟨boundaryCmd q,a,fun u F m hF hv => ?_⟩
  let B := (u+2)^a+u+F.natDegree+1
  let s := RAM.frame 0 [u,F.natDegree]
  have hs : s 0 = u := rfl
  have hd : s 1 = F.natDegree := rfl
  have huB : u≤B := by unfold B; omega
  have hdB : F.natDegree≤B := by unfold B; omega
  have hB : 1≤B := Nat.succ_pos _
  by_cases h : F.natDegree<u ∧ F.natDegree≠0
  · have hp := Nat.pos_of_ne_zero h.2
    obtain ⟨w,hr,hk,hw⟩ := hq u F m hF hp h.1 (hv hp h.1)
    have ht := boundaryCmd_ok hs hd huB hdB hB
      (fun _ _ => raisePeak hr (show (u+2)^a ≤ B by unfold B; omega))
    rw [ite_eq_left h] at ht
    exact ⟨w,ht,hk,hw.full hl hz hF hp h.1⟩
  · have ht := boundaryCmd_ok (q:=q) (m:=m) (m':=m) (t:=(u+2)^a) hs hd huB hdB hB
      (fun hd hp => (h ⟨hd,hp⟩).elim)
    rw [ite_eq_right h] at ht
    exact ⟨m,ht,Keeps.refl u (scratch u) m,easy hF h⟩

theorem prime_power {p : ℕ} (hp : p.Prime) (d : ℕ) :
    GeneratedLinear (p^(d+1)) ∧ GeneratedDivision (p^(d+1)) := by
  have : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt⟩
  let : NeZero (p^(d+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv'.mp (Cost.radix_unit d hp)
  exact ⟨generate_linear (Cost.radix_choice p) hz,generate_division (Cost.radix_choice p) hz⟩

end BSV2.Appendix.Product.Tape.Fixed
