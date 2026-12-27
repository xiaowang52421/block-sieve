import BSV2.PolyRowRead
import BSV2.PolyFixedOperand

/-! Generate the pretransformed constant in the current small row. Padding before the page gives the original standalone decoder exactly the same indices. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.RAM BSV2.RAM.Gen BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {b l : ℕ} [NeZero b] {z : ZMod b}
  {n u d t B T : X → ℕ} {P Q : X → Mem → Prop} {q : Cmd}
  {v : ∀ x, Fin (u x) → ZMod b}

def OperandInput (v : ∀ x, Fin (u x) → ZMod b) (x : X) (m : Mem) :=
  Machine.Raw m 0 (v x)

omit [NeZero b] in
theorem raw_input (p : Strip Γ u (fun x a m => Machine.Raw m a (v x))) :
    InputBlock Γ u (OperandInput v) := by
  refine p.implies (fun x a m hx i => ?_)
  simp only [Flat.atBase,Nat.zero_add]
  exact hx i

theorem zero_parameter (u : ℕ) : RAM.frame 0 [u,0] = RAM.push 0 u := by
  have hz : RAM.push 0 0 = (0 : Mem) := by funext i; cases i <;> rfl
  simp only [RAM.frame,hz]

theorem operand_strip (hl : l=2 ∨ l=3) (z : ZMod b) (hu : DenseValue Γ u)
    (p : Strip Γ u (fun x a m => Machine.Raw m a (v x))) :
    Strip Γ (fun x => u x+room (u x))
      (fun x a w => Recorded l z (Flat.atBase a w) (u x) (u x) (v x)) := by
  obtain ⟨cmd,k,hq⟩ := generate_operand hl z
  let M x := (u x+2)^k
  have hs : Short Γ.toFrame M := (hu.2.add (.const 2)).raised k
  have h : SourceRuns (OperandInput v) u (fun _ => 0) M M cmd
      (fun x w => Recorded l z w (u x) (u x) (v x)) := by
    intro x m hm
    obtain ⟨w,hr,_,hw⟩ := hq _ _ m hm
    rw [zero_parameter]
    exact ⟨w,hr,hw⟩
  have hh := extract (v:=v) hl h (raw_input p) hu (.const 0) hs hs hu (fun _ _ e => e)
  exact ((Strip.pad hu.1 hu.2).append hh).implies (fun _ _ _ hv => hv.2.atBase)

end BSV2.Appendix.Product.Tape.Fixed
