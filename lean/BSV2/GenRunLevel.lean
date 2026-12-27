import BSV2.RAMWorkCall
import BSV2.GenLong

/-! Separate the preparatory control base from the constant-time
frame. Raising the time allowance does not change memory or register values. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Frame A} {Δ : Frame B} {Θ : Frame C}
  {f : B → A} {g : C → B} {a n : A → ℕ}
  {P : A → Mem → Prop}

structure Allowance (Γ : Frame A) where
  base : Level A
  lo : ∀ x, Γ.control x ≤ base x
  hi : ∀ x, base x ≤ Γ.words x

namespace Allowance
variable (L : Allowance Γ)

def openAt (ha : Wide Γ a) : Scope A :=
  ⟨⟨L.base,Γ.words,L.hi,Γ.mem,Γ.regs⟩,a,ha⟩

def view (r : Live Γ Δ f) : Allowance Δ where
  base := ⟨fun y => L.base (f y),fun _ => L.base.two _⟩
  lo y := (r.time y).trans_le (L.lo _)
  hi y := (L.hi _).trans_eq (r.size y).symm

theorem read (ha : Wide Γ a) (hn : Frozen Γ n) : Read (L.openAt ha) n := by
  intro B Δ f t C Θ g u
  let l := t.toLive.trans u.live
  let Z : Frame C := {
    control := ⟨fun z => Γ.control (f (g z)),fun _ => Γ.control.two _⟩
    words := Θ.words
    le := fun z => (Γ.le _).trans_eq (l.size z).symm
    mem := Θ.mem
    regs := Θ.regs }
  have r : Live Γ Z (f ∘ g) := ⟨fun _ => rfl,l.size,l.slots⟩
  obtain ⟨e,W,T,hw,ht,h⟩ := (hn r).realize
  exact ⟨e,W,T,hw,ht.larger (fun z => (L.lo _).trans_eq (l.time z).symm),h⟩

end Allowance

end BSV2.RAM.Gen
