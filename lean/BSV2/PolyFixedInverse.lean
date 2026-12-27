import BSV2.PolyFixedBuild
import BSV2.LunaReachFixedInverse

/-! Generate the inverse series and list the first linear multiplier. The divisor remains intact below the output. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X Y : Type}
  {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {U a d i o j W : X → ℕ}

noncomputable section

theorem first_task [Nontrivial (ZMod b)] (hl : l=2 ∨ l=3) (z : ZMod b) :
    Task (domain b) (fun _ => 1) (fun j m =>
      Keeps j.U (2*j.U+room j.U) j.mem m ∧
      Recorded l z m (startAddr j.U) j.U (Poly.part j.U (Poly.reciprocal j.F))) := by
  refine (inverse_task b).chain ?_
  intro Y Δ f t hk
  have h := (domain_live b).trans t
  have hs := (live_brief h).short
  have ha : Frozen Δ (fun y => startAddr (f y).U) := (Frozen.const 3).mul (frozen_U h)
  have hp : Frozen Δ (fun y => 2*(f y).U) := (Frozen.const 2).mul (frozen_U h)
  have tr := build (v:=fun y => Poly.part (f y).U (Poly.reciprocal (f y).F)) hl z h
    ha ((Bound.const 3).mul hs) hp (fun y => (hk y).2)
    (fun y => by change 2*(f y).U+(f y).U≤3*(f y).U; omega)
  refine tr.weaken ?_
  intro y m hm
  have hh := hm.1
  rw [← end_eq] at hh
  exact ⟨(hk y).1.adjacent hh,hm.2⟩

end

end BSV2.Appendix.Product.Tape.Fixed
