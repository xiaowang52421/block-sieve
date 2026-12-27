import BSV2.RAMPassRun

/-! Repack the complete physical layer into scale-dependent batches. Last incomplete words and last incomplete batches are both covered. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

abbrev Plate (z : WideJob p d b) :=
  Fin z.val.packs → Site z → V (p^(d+1)) z.val.lanes

def extent (z : WideJob p d b) := z.val.packs*(points z*rankAt z)
def groupCount (z : WideJob p d b) (k : ℕ) := chunks z.val.P.r (k*z.val.lanes)

def FitsTray (z : WideJob p d b) (v : Request) (β : ℕ) :=
  z.val.packs ≤ blockCount z v β * v.groups

omit [Fact (1<p^(d+1))]

theorem extent_eq (z : WideJob p d b) : extent z = z.val.layerSize := by
  exact (congrArg (fun r => z.val.packs*(points z*r)) (rank_shift z).symm).trans (full_size z)

theorem group_pos (z : WideJob p d b) {k : ℕ} (hk : 0<k) :
    0<groupCount z k :=
  Nat.pos_of_mul_pos_right (z.val.P.lanesPos.trans_le
    (chunk_cover _ (Nat.mul_pos hk (shape.pos z.val))))

theorem pack_bound (z : WideJob p d b) {k : ℕ} (hk : 0<k) :
    z.val.packs ≤ k * groupCount z k := by
  rw [packs,chunk_minimal _ _ (shape.pos _),Nat.mul_comm k,Nat.mul_assoc]
  exact chunk_cover _ (Nat.mul_pos hk (shape.pos _))

theorem FitsTray.cost (h : FitsTray z v β) :
    extent z ≤ cells z v (blockCount z v β) := Nat.mul_le_mul_right _ h

def pindex (h : FitsTray z v β) (j : Fin z.val.packs) : Fin (blockCount z v β*v.groups) :=
  j.castLE h

def stretch (β : ℕ) (v : Request) (D : Plate z) : BundleInput z v β :=
  fun t g => if h : (digit t g).val < z.val.packs then D ⟨_,h⟩ else 0

def shrink (h : FitsTray z v β) (D : BundleInput z v β) : Plate z :=
  fun j => D (pindex h j).divNat (pindex h j).modNat

theorem shrink_stretch (h : FitsTray z v β) (D : Plate z) : shrink h (stretch β v D) = D := by
  funext j
  unfold shrink stretch
  rw [digit_join,dite_eq_left (show (pindex h j).val<z.val.packs from j.isLt)]
  rfl

end WideJob
end

end BSV2.RAM.Main.Job
