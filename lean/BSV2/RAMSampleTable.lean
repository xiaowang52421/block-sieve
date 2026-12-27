import BSV2.RAMSampleCall

/-! Compile the requested interval on the live frame. A subsequent refill of
the batch area cannot invalidate the generated program. -/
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

variable {q : X → Request} {z : WideJob p d b} {v : Request} {m w : Mem}
  [Fact (1<p^(d+1))]

def Records (c : ℕ) (z : WideJob p d b) (v : Request) (m : Mem) :=
  BareSeed (ambient z) ((engine p d b).keys z) ((engine p d b).reference z v.ref)
    ((engine p d b).slice z v.lo v.hi)
    (board (v.board c z.val.n) (axes z) (strideAt z) (points z) (rankAt z)
      (2*clockAt z) v.groups) (strideAt z) (clockAt z) m

theorem Records.preserve {len : ℕ} (r : Records c z v m)
    (a : Admissible c z v) (g : Capacity F c h z) (hk : Keeps (v.data c z.val.n) len m w) :
    Records c z v w := by
  have hl := Slice.place g.ready (show c+6≤Slice.degree F c from le_max_right ..)
    a.room a.length
  exact BareSeed.retain r (fun _ hj => hk _ (.inl (hj.trans_le (before_buffer hl))))

theorem compile_request (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      (∃ len, Keeps ((q y).board c (u y).val.n) len (Γ.mem y) w) ∧ Records c (u y) (q y) w) := by
  obtain ⟨k,H⟩ := prepare_segment (u:=u) t (e.origin.num.add
    (Slice.powQuick ((input_size t).add (.const 2)) (c+1)))
    e.lo e.hi e.ref (fun y => (ok y).tick)
  exact (scalar u h k H).post fun y _ hw =>
    ⟨⟨_,hw.1⟩,hw.2 (points (u y)) (q y).groups⟩

def sectionMatrix (z : WideJob p d b) (v : Request) :=
  Tensor.chain (sectionOf v.lo v.hi ((engine p d b).list z))

theorem section_eval (z : WideJob p d b) (v : Request) (i) :
    Sync.run ((engine p d b).slice z v.lo v.hi i) (clockAt z) =
      (sectionMatrix z v i).mulVec :=
  (engine p d b).slice_act z v.lo v.hi i

end WideJob
end

end BSV2.RAM.Main.Job
