import BSV2.RAMWorkInverse

/-! Generate adjacent lookup tables for a bijection and its inverse. The inverse
can reuse scratch of the first pass as soon as that pass finishes. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {m n a z : X → ℕ} {k : ∀ x, Fin (m x) → Fin (n x)}

def Directions {M N : ℕ} (w : Mem) (a : ℕ) (e : Fin M ≃ Fin N) :=
  AddrTable w a e ∧ AddrTable w (a+M) e.symm

variable {e : ∀ x, Fin (m x) ≃ Fin (n x)} {R : X → ℕ}

theorem Work.directions (ha : Frozen Γ a) (hm : Frozen Γ m) (hn : Wide Γ n)
    (h : Work Γ R (fun x w => Keeps (a x) (R x) (Γ.mem x) w ∧ AddrTable w (a x) (e x))) :
    Work Γ (fun x => R x+m x) (fun x w =>
      Keeps (a x) (R x + (m x + n x)) (Γ.mem x) w ∧ Directions w (a x) (e x)) := by
  refine h.seq (S:=m) ?_
  intro Y Δ f t H
  refine (Work.inverse (e:=fun y => e (f y)) (ha.scope t) ((ha.add hm).scope t)
    (hm t) (t.wide hn) (fun _ => le_rfl) (fun y => (H y).2)).post ?_
  intro y w hw
  refine ⟨fun j hj => ?_,hw.2⟩
  exact (hw.1 j (by omega)).trans ((H y).1 j (by omega))

end BSV2.RAM
