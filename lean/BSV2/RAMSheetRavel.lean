import BSV2.RAMSheetStacks

/-! Regroup bands and extension coordinates without changing a physical cell. -/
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
omit [Fact (1<p^(d+1))]

theorem digit_prod {m n : ℕ} (x : Fin m) (y : Fin n) :
    digit x y=finProdFinEquiv (x,y) :=
  Fin.ext (by change x.val*n+y.val=y.val+n*x.val; ac_rfl)

abbrev Expanded (z : WideJob p d b) (v : Request) := Series z (v.expand (aux z v))

def ravel (Y : Expanded z v) : Blocks z v (columns z v) :=
  fun c g => Y c.divNat (digit c.modNat g)

def layOut (D : Blocks z v (columns z v)) : Expanded z v :=
  fun j i => D (digit j i.divNat) i.modNat

theorem lay_ravel (Y : Expanded z v) : layOut (ravel Y) = Y := by
  funext (j : Fin (samples z v)) (i : Fin (aux z v * v.groups))
  simp only [layOut,ravel,(digit_split ..).1,(digit_split ..).2,digit_join]

theorem ravel_lay (D : Blocks z v (columns z v)) : ravel (layOut D) = D := by
  funext j g
  simp only [layOut,ravel,(digit_split ..).1,(digit_split ..).2,digit_join]

theorem expanded_cells (z : WideJob p d b) (v : Request) :
    cells z v (columns z v) = samples z v * volume z (v.expand (aux z v)) := by
  unfold cells columns volume Request.expand
  dsimp only
  simp only [Nat.mul_assoc]

theorem expanded_offset (j : Fin (samples z v)) (c : Fin (aux z v)) (g : Fin v.groups) :
    startAt z v a (digit j c).val + g.val*(points z*rankAt z) =
    startAt z (v.expand (aux z v)) a j.val + (digit c g).val*(points z*rankAt z) := by
  change a + (j.val * aux z v + c.val) * (v.groups * _) + _ =
    a + j.val * (aux z v * v.groups * _) + (c.val * v.groups + g.val) * _
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem stack_flat (Y : Expanded z v) :
    Stack z (v.expand (aux z v)) a Y m ↔ Tray z v a (ravel Y) m := by
  constructor
  · intro h u g
    obtain ⟨j,c,rfl⟩ : ∃ j c, digit j c=u := ⟨_,_,digit_join u⟩
    simp only [ravel,(digit_split ..).1,(digit_split ..).2,expanded_offset (z:=z) (v:=v)]
    exact h j (digit c g)
  intro h (j : Fin (samples z v)) u
  obtain ⟨c,g,rfl⟩ : ∃ c : Fin (aux z v), ∃ g : Fin v.groups, digit c g=u :=
    ⟨_,_,digit_join u⟩
  have h' := h (digit j c) g
  simp only [ravel,(digit_split ..).1,(digit_split ..).2,expanded_offset (z:=z) (v:=v)] at h'
  exact h'

end WideJob
end

end BSV2.RAM.Main.Job
