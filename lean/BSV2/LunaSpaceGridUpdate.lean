import BSV2.LunaScaleGridPair
import BSV2.GridRunBufferStep
import BSV2.GridRunLow

/-! Consume the exceptional plate before reusing its slot for the normal transform. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM.Gen
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Kernel (p^(d+1))} {c : ℕ} {j i : X → ℕ}

theorem Meter.updateForward (M : Meter Γ u F c j) (hi : Frozen Γ i)
    (he : ∀ y, i y < (sectionProgram (u y)).length)
    (D B A E : ∀ y, Plate (u y)) :
    Transition Γ u false j
      (fun y => putAt (low (frontBank (u y) (D y) (B y) (A y))) 3 (E y))
      (fun y => frontBank (u y) (D y) (B y + E y)
        (normalAt (u y) false (j y) (i y) (he y) (A y))) (fun y => pieceFee F (u y) (j y)) := by
  let : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  let N y := normalAt (u y) false (j y) (i y) (he y) (A y)
  let C₁ y := putAt (low (frontBank (u y) (D y) (B y) (A y))) 3 (E y)
  let C₂ y := putAt (C₁ y) 1 (B y + E y)
  let C₃ y := putAt (C₂ y) 3 (N y)
  have add := M.add (rev:=false) (C:=C₁) (D:=E) (A₀:=B)
    (by decide : 3<8) (by decide : 1<8) (by decide) (fun _ => rfl) (fun _ => rfl)
  have normal := M.writeNormal (C:=C₂) (D:=A) false (by decide : 2<8)
    (by decide : 3<8) (by decide) hi he (fun _ => rfl)
  have copy := M.copy (rev:=false) (C:=C₃) (D:=N) (by decide : 3<8)
    (by decide : 2<8) (by decide) (fun _ => rfl)
  exact ((add.chain normal).chain copy).keep_bank (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end
end BSV2.RAM.GridRun.Job.WideJob
