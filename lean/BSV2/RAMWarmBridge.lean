import BSV2.RAMWarmAction
import BSV2.RAMWarmRank
import BSV2.GenGroupConjugate

/-! The actual design fixes all parameters of the reindexing theorem. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}

abbrev engine (p d b : ℕ) [Fact p.Prime] := kit (p:=p) (d:=d) (b:=b)
abbrev points (z : WideJob p d b) := Grid.total ((engine p d b).grid z)
abbrev code (z : WideJob p d b) := Radix.code ((engine p d b).keys z)
abbrev access (z : WideJob p d b) := (engine p d b).sites z
abbrev input (z : WideJob p d b) (rev : Bool) (j : ℕ) (A : z.val.StripeRow) :=
  (z.val.sourceRows rev j A).relabel (access z) (rank_shift z)
abbrev output (z : WideJob p d b) (rev : Bool) (j : ℕ) (A : z.val.StripeRow) :=
  (z.val.resultRows rev j A).relabel (access z) (rank_shift z)

theorem number (z : WideJob p d b) : points z=z.val.P.N := (engine p d b).total z

theorem full_size (z : WideJob p d b) :
    z.val.packs*(points z*z.val.U)=z.val.layerSize := by
  rw [number,layer_bytes]

theorem point_count (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => points (u y)) := by
  intro Y Δ g v
  exact (shape.cols (t.trans v)).congr fun _ => (number _).symm

theorem global_eq [Fact (1<p^(d+1))] (z : WideJob p d b) (rev : Bool)
    (j : ℕ) (A : z.val.StripeRow) :
    Slice.global (ambient z) ((engine p d b).factors z) rev (input z rev j A) =
      output z rev j A :=
  (engine p d b).conjugate z z.val.basis (rank_shift z) (same_product z)
    rev (z.val.sourceRows rev j A)

end WideJob
end

end BSV2.RAM.Main.Job
