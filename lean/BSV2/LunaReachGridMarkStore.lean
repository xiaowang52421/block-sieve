import BSV2.LunaReachGridMarks

/-! One store marks a known address, even if the address was already marked. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {dst loc : X → ℕ} {x : ∀ y, AddressAt (u y)}

theorem flags_mark {α : Type} [DecidableEq α] {N : ℕ} {e : α ↪ Fin N}
    {A : Finset α} {m : Mem} {d : ℕ} (h : Flags m d (A.map e)) (x : α) :
    Flags (write m (d+(e x).val) 1) d ((A ∪ {x}).map e) := by
  intro i
  by_cases hi : i = e x
  · subst i
    simp [write]
  · have hv : i.val ≠ (e x).val := fun he => hi (Fin.ext he)
    simp [write,h i,hi,hv]

theorem MarksSet.singleton (hd : Frozen Γ dst)
    (hx : Frozen Γ (fun y => (code (u y) (x y)).val)) :
    MarksSet Γ u dst loc (fun _ => 0) (fun y => {x y}) := by
  intro Y Δ f t A H
  apply Scaled.lift
  refine Work.store ((hd t).add (hx t)) (.const 1) ?_
  intro y
  refine ⟨⟨Δ.mem y,⟨0,Keeps.refl _ _ _⟩,
    Keeps.write_at (Nat.le_add_right ..) (Nat.add_lt_add_left (code (u (f y)) (x (f y))).isLt _) _⟩,?_⟩
  exact flags_mark (H y).2 (x (f y))

end
end BSV2.RAM.GridRun.Job.WideJob

