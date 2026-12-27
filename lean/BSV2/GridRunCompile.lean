import BSV2.GridRunSpans
import BSV2.LunaMovesGridRequest
import BSV2.LunaEdgesGridPrepare
import BSV2.LunaEdgesGridCharge
import BSV2.LunaMovesGenericWork

/-! Generate a fresh interval, preserve the record while filling its buffer and charge all arguments of the cold call. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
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

variable {F : Kernel (p^(d+1))} {c h : ℕ}
variable {q : X → Request} {z : WideJob p d b} {v : Request} {m w : Mem}


theorem Records.preserve {len : ℕ} (r : Records c z v m)
    (a : Admissible c z v) (g : Capacity F c h z) (hk : Keeps (v.data c z.val.n) len m w) :
    Records c z v w := by
  have hl := GenericSpace.gap (t:=v.origin) g.ready.envelope
    (g.ready.memory.trans g.size) (g.ready.data.trans g.size) a.length g.size
  apply BareSeed.retain r
  intro i hi
  refine hk _ (.inl (hi.trans_le ?_))
  change (board (Slice.boardAt z.val.n (2*c) v.origin) z.val.P.G z.val.P.F z.val.P.N z.val.P.U (2*z.val.P.ticks) v.groups).mirror ≤ Slice.dataAt z.val.n (2*c) v.origin
  have h₀ := (Nat.le_add_right ..).trans hl
  unfold Slice.buf Board.stop at h₀
  refine le_trans ?_ ((le_max_left ..).trans h₀)
  apply le_trans _ (Nat.le_add_right ..)
  simp only [board,Ports.block,Grid.Score.maskAt]
  omega

theorem compile_request [Fact (1<p^(d+1))] (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      (∃ len, Keeps ((q y).board c (u y).val.n) len (Γ.mem y) w) ∧ Records c (u y) (q y) w) := by
  obtain ⟨k,H⟩ := prepare_segment (u:=u) t (e.origin.num.add
    (Slice.powQuick ((input_size b t).add (.const 2)) (2*c+1)))
    e.lo e.hi e.ref (fun y => (ok y).tick)
  exact (scalar u h k H).post fun y _ hw =>
    ⟨⟨_,hw.1⟩,hw.2 (points (u y)) (q y).groups⟩

variable [Fact p.Prime]

theorem run (op : Slice.Mode) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y))
    (qc : ∀ y, Capacity F c h (u y))
    (hr : ∀ y, Records c (u y) (q y) (Γ.mem y))
    (D : ∀ y, Lot (u y) (q y)) (hd : ∀ y, Groups (code (u y)) (Γ.mem y) ((q y).data c (u y).val.n) (D y)) :
    Work Γ (fun y => charge op F h (u y) (q y)) (fun y w =>
      Keeps (q y).origin (((u y).val.n+2)^(2*c+5)) (Γ.mem y) w ∧
      Groups (code (u y)) w ((q y).data c (u y).val.n) (response op (u y) (q y) (D y))) := by
  let : NeZero (p^(d+1)) := F.nz
  have a := op.genericWork F.source (express_call (u:=u) t e) fun y =>
    request_run op (qc y) (ok y).room (ok y).length (ok y).pos (ok y).block (hr y) (D y) (hd y)
  exact a.cost (.const 11) (fun y => by omega)

end WideJob
end

end BSV2.RAM.GridRun.Job
