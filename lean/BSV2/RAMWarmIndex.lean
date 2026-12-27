import BSV2.RAMWarmInvoke
import BSV2.GenGroupLookup

/-! Generate the mixed-radix permutation from the live machine parameters. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section

variable {u : X → WideJob p d b} {loc : X → ℕ}

theorem prepare_index (t : Live (frame p d b) Γ (fun z => (u z).val))
    (hl : Quick Γ loc) :
    ∃ k, Work Γ (fun z => ((u z).val.P.N+1)*limit (u z).val.n^k) (fun z w =>
      Keeps (loc z) (((u z).val.P.N+1)*limit (u z).val.n^k) (Γ.mem z) w ∧
      ∀ i : Fin (u z).val.P.N, w (loc z+i.val) =
        ((kit (p:=p) (d:=d) (b:=b)).index (u z) i).val) := by
  let L := (warm p d b).view t
  have e := liftTo (u:=u) t hl.wide
  obtain ⟨k,h⟩ := L.array hl (((kit (p:=p) (d:=d) (b:=b)).table settings.period).scope e)
    (settings.period.scope e)
  refine ⟨k,h.post fun z w hw => ⟨hw.1,fun i => ?_⟩⟩
  exact (hw.2 i.val i.isLt).trans ((kit (p:=p) (d:=d) (b:=b)).lookup (u z) i)

end

end BSV2.RAM.Main.Job
