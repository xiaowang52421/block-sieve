import BSV2.RAMSampleExecute
import BSV2.RAMBatchCopy

/-! A caller-selected scratch base accommodates a stack of previously computed
vectors. All segment generation and replay takes place above this base. -/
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

variable {q : X → Request} {z : WideJob p d b} {v : Request}

def volume (z : WideJob p d b) (v : Request) := v.groups*(points z*rankAt z)

theorem Request.order (v : Request) (c n : ℕ) :
    v.origin≤v.board c n ∧ v.board c n≤v.data c n :=
  ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem Express.data (c : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) : Frozen Γ (fun y => (q y).data c (u y).val.n) := by
  intro Y Δ f v
  have n := (input_size (t.trans v)).add (.const 2)
  exact ((e.origin v).add (Slice.powQuick n (c+1))).add (Slice.powQuick n (c+3))

theorem order_fast (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => rankAt (u y)) :=
  fun _ _ _ w => (shape.rank (t.trans w)).congr fun _ => rank_shift _

theorem volume_fast (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) : Frozen Γ (fun y => volume (u y) (q y)) :=
  e.groups.mul ((point_count (u:=u) t).mul (order_fast (u:=u) t))

def Above (a : ℕ) (m w : Mem) := ∃ l, Keeps a l m w

namespace Above
variable {m w r : Mem} {a s t : ℕ}

theorem of_keeps (h : Keeps s t m w) (e : a≤s) : Above a m w :=
  ⟨s+t,h.subset e (Nat.le_add_left ..)⟩

theorem trans (h : Above a m w) (g : Above a w r) : Above a m r := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,g⟩ := g
  exact ⟨i+j,(h.subset le_rfl (Nat.add_le_add_left (Nat.le_add_right ..) _)).trans
    (g.subset le_rfl (Nat.add_le_add_left (Nat.le_add_left ..) _))⟩

theorem read (h : Above a m w) (e : s<a) : w s=m s := by
  obtain ⟨_,h⟩ := h
  exact h _ (.inl e)

theorem count (h : Above v.origin m w) (ok : Admissible c z v) :
    w (countAt z)=m (countAt z) := h.read ok.start

end Above

end WideJob
end

end BSV2.RAM.Main.Job
