import BSV2.RAMBatchMemory

/-! Read-only buffers on either side of a mutable destination. A packed zero is
computed at its true bit width. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
open Appendix.Product.Machine.Scale (Groups)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a z k N M U : X → ℕ}

section
variable {m w : Mem} {a n s t : ℕ}

def Separate (a n s t : ℕ) := a+n≤s ∨ s+t≤a

theorem Separate.symm (h : Separate a n s t) : Separate s t a n := Or.symm h

theorem Separate.keep (h : Separate a n s t) (hw : Keeps s t m w) :
    ∀ r, a≤r → r<a+n → w r=m r := by
  unfold Separate at h
  exact fun _ _ _ => hw _ (by omega)

theorem AddrTable.retain {M : ℕ} {e : Fin n ≃ Fin M} (h : AddrTable m a e)
    (hw : Keeps s t m w) (hs : Separate a n s t) : AddrTable w a e :=
  fun i => (hs.keep hw _ (Nat.le_add_right ..) (Nat.add_lt_add_left i.isLt _)).trans (h i)
end

theorem PackedQuery.guard {P : X → Prop} [DecidablePred P] {A : ∀ x, V b (L x)}
    (ht : Test Γ P) (hv : PackedQuery Γ A)
    (hl : Quick Γ L) (hs : Wide Γ (fun x => 2^(b*L x))) :
    PackedQuery Γ (fun x => if P x then A x else 0) := by
  refine PackedQuery.casesOn ht (fun t h => ?_) (fun t h => ?_)
  · exact (hv.scope t).congr (fun y => (ite_eq_left (h y)).symm)
  exact ((PackedQuery.blank hl hs).scope t).congr (fun y => (ite_eq_right (h y)).symm)

end BSV2.RAM
