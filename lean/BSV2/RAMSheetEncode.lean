import BSV2.RAMSheetKeep

/-! One fixed word program reads the physical table and forms the entire stack of coded packets. -/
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
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]

variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
variable {src : X → ℕ}
open Gen.Curve (rootAt)

theorem packets_run (t : Live (frame p d b) Γ (fun y => (u y).val))
    (E : Express Γ q) (S : Sizes Γ u q s) (ha : Frozen Γ loc)
    (tab : ∀ y, preparedAt (u y) (q y) (loc y) (Γ.mem y))
    (hg : ∀ y, 0<(q y).groups)
    (hz : Frozen Γ src) (hd : Frozen Γ dst)
    (hl : ∀ y, endBank (u y) (q y) (loc y) ≤ dst y)
    (hi : ∀ y, src y + (blockCount (u y) (q y) (s y))*volume (u y) (q y) ≤ (q y).origin)
    (ho : ∀ y, dst y + (columns (u y) (q y))*volume (u y) (q y) ≤ (q y).origin)
    {D : ∀ y, Blocks (u y) (q y) (blockCount (u y) (q y) (s y))}
    (hD : ∀ y, Tray (u y) (q y) (src y) (D y) (Γ.mem y)) :
    Work Γ (fun y => (e y).toBands.fee (volume (u y) (q y))) (fun y w =>
      Above (dst y) (Γ.mem y) w ∧
      Stack (u y) ((q y).expand (aux (u y) (q y))) (dst y) (packets (D y)) w) := by
  have h : Hankel.Ready Γ (fun y => (e y).toBands) dst :=
    Hankel.prepare_forward (B:=fun y => Curve.basis p d (samples (u y) (q y)))
      (t:=fun y => rootAt p d _) (fun y => (e y).count) S.rows S.slots S.rank ha hl tab
  have end' y := (Nat.le_add_right ..).trans (ho y)
  have pos y := Curve.rank_pos p d (samples (u y) (q y))
  refine (Hankel.run (D:=fun y => vectors (D y)) (radix_choice p) (radix_unit d hp.out)
    h E.origin (volume_fast (u:=u) t E) (width.scope t) (t.wide (bitSpace _))
    end' (fun y => shape.pos _) (fun y => volume_pos _ _ (hg y))
    (fun y => Nat.mul_pos (pos y) (Nat.mul_pos (pos y) (pos y)))
    (fun y => (SparseCount.need_pos ..).trans_le (e y).count)
    hz (fun y => (vector_memory _).mp (hD y)) hi hd (fun _ => le_rfl) ho).post ?_
  intro y w hw
  obtain ⟨⟨v,hv,hk⟩,hh⟩ := hw
  refine ⟨(Above.of_keeps hv (end' y)).trans ⟨_,hk⟩,(stack_flat _).mpr ( (vector_memory _).mpr ?_)⟩
  exact (congrArg (Appendix.Product.Machine.Vectors w (dst y)) ((e y).fast_encode (D y))).mp hh

end WideJob
end

end BSV2.RAM.Main.Job
