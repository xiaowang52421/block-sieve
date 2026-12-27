import BSV2.RAMSheetRavel
import BSV2.RAMDotLane

/-! Block-level interpretation in each direction, including the default zero at unassigned sites. -/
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

open RowMem
variable {z : WideJob p d b} {v : Request} {β i J : ℕ}
  {m : Mem} {a : ℕ}

omit [Fact (1<p^(d+1))] in
theorem block_mix {K R : ℕ} (S : Finset (AddressAt z))
    (W : Fin (points z) → Fin K → Fin R → ZMod (p^(d+1))) (D : Blocks z v R)
    (k : Fin K) (g : Fin v.groups) (x : Site z) (l : Fin z.val.lanes) :
    blocksOf (Mixer.mix (S.map (code z).toEmbedding) W (asRows D)) k g x l =
      if x.1 ∈ S then ∑ r, W (code z x.1) k r * D r g x l else 0 := by
  unfold blocksOf
  rw [Mixer.at_lane]
  simp only [equiv_mem,Equiv.symm_apply_apply,asRows,(digit_split ..).1,(digit_split ..).2]

namespace AtScale

def receive (e : AtScale z v β i) (Y : Expanded z v) : Blocks z v (blockCount z v β) :=
  blocksOf (e.release (asRows (ravel Y)))

def sendRows (e : AtScale z v β i) (D : Blocks z v (blockCount z v β)) : Expanded z v :=
  layOut (blocksOf (e.injectRows (asRows D)))

theorem receive_at (e : AtScale z v β i) (Y : Expanded z v) (t : OutputAt z v β)
    (g : Fin v.groups) (x : Site z) (l : Fin z.val.lanes) :
    e.receive Y t g x l = if x.1 ∈ rowsAt z v β i then
      ∑ r, e.coefficientsAt (code z x.1) t r * ravel Y r g x l else 0 :=
  block_mix (rowsAt z v β i) e.coefficientsAt (ravel Y) t g x l

theorem send_at (e : AtScale z v β i) (D : Blocks z v (blockCount z v β))
    (r : Fin (columns z v)) (g : Fin v.groups) (x : Site z) (l : Fin z.val.lanes) :
    ravel (e.sendRows D) r g x l = if x.1 ∈ rowsAt z v β i then
      ∑ t, e.coefficientsAt (code z x.1) t r * D t g x l else 0 := by
  rw [sendRows,ravel_lay]
  exact block_mix (rowsAt z v β i) (fun j c k => e.coefficientsAt j k c) D r g x l

end AtScale

end WideJob
end

end BSV2.RAM.Main.Job
