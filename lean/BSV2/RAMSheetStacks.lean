import BSV2.RAMSheetApply

/-! An exact memory equivalence between stacked batches and a single row family, with no data movement. -/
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

abbrev Blocks (z : WideJob p d b) (v : Request) (J : ℕ) := Fin J → Lot z v

def asRows (D : Blocks z v J) : StripeData z v J :=
  fun i j => D i.divNat i.modNat ((code z).symm j.1,j.2)

def blocksOf (D : StripeData z v J) : Blocks z v J :=
  fun j g x => D (digit j g) (code z x.1,x.2)

theorem blocks_rows (D : Blocks z v J) : blocksOf (asRows D) = D := by
  funext j g x
  simp only [blocksOf,asRows,(digit_split ..).1,(digit_split ..).2,Equiv.symm_apply_apply]

theorem rows_blocks (D : StripeData z v J) : asRows (blocksOf D) = D := by
  funext i j
  simp only [blocksOf,asRows,digit_join,Equiv.apply_symm_apply]

def Tray (z : WideJob p d b) (v : Request) (a : ℕ) (D : Blocks z v J) (m : Mem) :=
  ∀ i, Groups (code z) m (startAt z v a i.val) (D i)

theorem row_offset (j : Fin J) (g : Fin v.groups) :
    a+(digit j g).val*(points z*rankAt z) =
      startAt z v a j.val + g.val*(points z*rankAt z) := by
  change a+(j.val*v.groups+g.val)*_ = a+j.val*(v.groups*_) + _
  rw [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem tray_rows (D : Blocks z v J) :
    Tray z v a D m ↔ PackedRows m a (asRows D) := by
  rw [PackedRows.groups (code z)]
  constructor
  · intro H y x l
    obtain ⟨j,g,rfl⟩ : ∃ j g, digit j g=y := ⟨_,_,digit_join y⟩
    simp only [Appendix.Product.Machine.Scale.row,PackedRows.labeled,asRows,(digit_split ..).1,(digit_split ..).2,
      Equiv.symm_apply_apply,row_offset (z:=z) (v:=v)]
    exact H j g x l
  intro H j g x l
  have h := H (digit j g) x l
  simp only [Appendix.Product.Machine.Scale.row,PackedRows.labeled,asRows,(digit_split ..).1,(digit_split ..).2,
    Equiv.symm_apply_apply,row_offset (z:=z) (v:=v)] at h
  exact h

end WideJob
end

end BSV2.RAM.Main.Job
