import BSV2.RAMWarmIndex
import BSV2.RAMWorkDirections

/-! Both address translations are materialised with one long run and one linear pass. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section

variable {u : X → WideJob p d b} {loc : X → ℕ}

abbrev chart (z : WideJob p d b) := (kit (p:=p) (d:=d) (b:=b)).index z

theorem prepare_permutation (t : Live (frame p d b) Γ (fun z => (u z).val))
    (hl : Frozen Γ loc) :
    ∃ k, Work Γ (fun z => ((u z).val.P.N+1)*limit (u z).val.n^k + (u z).val.P.N)
      (fun z w => Keeps (loc z) (((u z).val.P.N+1)*limit (u z).val.n^k +
        ((u z).val.P.N+(u z).val.P.N)) (Γ.mem z) w ∧ Directions w (loc z) (chart (u z))) := by
  let K := kit (p:=p) (d:=d) (b:=b)
  obtain ⟨k,q⟩ := prepare_index (u:=u) t hl.num
  have bound := (shape.cols t).wide.congr (fun z => (K.total (u z)).symm)
  have H := Work.directions (e:=fun z => chart (u z)) hl (shape.cols.scope t) bound q
  refine ⟨k,H.post fun z _ hw => ⟨?_,hw.2⟩⟩
  exact hw.1.subset le_rfl (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (K.total (u z)).le _) _) _)

end

end BSV2.RAM.Main.Job
