import BSV2.RAMSheetBill
import BSV2.RAMDotRun

/-! Keep the table in the original CRT ordering and use the inverse chart when accessing the physical grid. -/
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

variable {z : WideJob p d b} {v : Request} {β i : ℕ}
variable {m w : Mem} {a g len : ℕ}
open RowMem

def enabled (z : WideJob p d b) (v : Request) (β i : ℕ) :=
  (rowsAt z v β i).map (code z).toEmbedding

theorem equiv_mem {A B : Type} (C : A ≃ B) (S : Finset A) (y : B) :
    y ∈ S.map C.toEmbedding ↔ C.symm y ∈ S := by
  obtain ⟨x,rfl⟩ := C.surjective y
  rw [C.symm_apply_apply]
  exact Finset.mem_map' C.toEmbedding

theorem enabled_iff (j : Fin (points z)) :
    j ∈ enabled z v β i ↔ (code z).symm j ∈ rowsAt z v β i :=
  equiv_mem (code z) _ j

omit [Fact (1<p^(d+1))] in
theorem unchart (z : WideJob p d b) (j : Fin (points z)) :
    access z ((chart z).symm j)=(code z).symm j :=
  (access z).apply_symm_apply _

namespace AtScale

theorem Stored.retain {e : AtScale z v β i} (h : e.Stored a m)
    (hk : Keeps g len m w) (hg : a+sheetSize z v β≤g) : e.Stored a w := by
  intro j k
  have he : j.val*spanSize z v β+(placeKey z v β k).val < sheetSize z v β := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ j.isLt)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (placeKey z v β k).isLt _
  exact (hk _ (.inl ((Nat.add_lt_add_left he a).trans_le hg))).trans (h j k)

theorem ticket_le (e : AtScale z v β i) (x : AddressAt z) (k : Place z v β) :
    e.ticket x k ≤ p^(d+1) := by
  unfold ticket
  split
  · exact ZMod.val_lt _
  exact Nat.zero_le _

def coefficientsAt (e : AtScale z v β i) (j : Fin (points z)) (t : OutputAt z v β)
    (w : Fin (samples z v * aux z v)) : ZMod (p^(d+1)) :=
  ↑(e.ticket ((code z).symm j) (t,w.divNat,w.modNat)-1)

theorem weight_eq (e : AtScale z v β i) (x : AddressAt z) (hx : x ∈ rowsAt z v β i)
    (t : OutputAt z v β) (j : Fin (samples z v)) (c : Fin (aux z v)) :
    e.coefficientsAt (code z x) t (digit j c) = e.matrixAt _ hx t (j,c) := by
  rw [coefficientsAt,(code z).symm_apply_apply,(digit_split ..).1,(digit_split ..).2,
    e.payload x hx,ZMod.natCast_zmod_val]

end AtScale

end WideJob
end

end BSV2.RAM.Main.Job
