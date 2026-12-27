import BSV2.RAMBatchBitmap

/-! Forward and return transfers use the inverse and direct tables respectively.
In both cases, support is read in the original numbering. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
open Appendix.Product.Machine.Scale (Groups)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a z k N M U : X → ℕ}
variable {r s : X → ℕ} {S : ∀ x, Finset (Fin (M x))}
  {e : ∀ x, Fin (M x) ≃ Fin (N x)}

theorem Work.enter {D : ∀ x, Rows b (L x) (k x) (M x) (U x)}
    (skip : Bool) (ha : Frozen Γ a) (hz : Frozen Γ z) (hr : Frozen Γ r) (hf : Frozen Γ s)
    (hk : Quick Γ k) (hM : Frozen Γ M) (hN : Frozen Γ N) (hU : Frozen Γ U)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (ht : ∀ x, Directions (Γ.mem x) (r x) (e x))
    (hd : ∀ x, PackedRows (Γ.mem x) (a x) (D x))
    (hm : ∀ x, Flags (Γ.mem x) (s x) (S x))
    (st : ∀ x, Separate (r x) (M x+N x) (z x) (k x*(N x*U x)))
    (sd : ∀ x, Separate (a x) (k x*(M x*U x)) (z x) (k x*(N x*U x)))
    (sf : ∀ x, Separate (s x) (M x) (z x) (k x*(N x*U x))) :
    Work Γ (fun x => k x*(N x*U x)) (fun x w =>
      Keeps (z x) (k x*(N x*U x)) (Γ.mem x) w ∧
      PackedRows w (z x) ((D x).route (e x).symm (fun j => allows skip (S x) ((e x).symm j)))) := by
  refine Work.route (e:=fun x => (e x).symm) (P:=fun x => (fun j => allows skip (S x) ((e x).symm j))) ha hz
    (hr.add hM) hk hN hM hU hl hs (fun x => (ht x).2) hd ?_ sd ?_
  · intro x
    have q := st x
    unfold Separate at *
    omega
  intro Y Δ f t j cj cv H
  have q := Flags.test (S:=fun y => S (f y)) (i:=fun y => (e (f y)).symm (j y))
    (fun y => (hm _).retain (H y) (sf _)) (hf t) cv
  exact (Test.constant (skip=true)).or q

theorem Work.leave {D : ∀ x, Rows b (L x) (k x) (N x) (U x)}
    (skip : Bool) (ha : Frozen Γ a) (hz : Frozen Γ z) (hr : Frozen Γ r) (hf : Frozen Γ s)
    (hk : Quick Γ k) (hM : Frozen Γ M) (hN : Frozen Γ N) (hU : Frozen Γ U)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (ht : ∀ x, Directions (Γ.mem x) (r x) (e x))
    (hd : ∀ x, PackedRows (Γ.mem x) (a x) (D x))
    (hm : ∀ x, Flags (Γ.mem x) (s x) (S x))
    (st : ∀ x, Separate (r x) (M x+N x) (z x) (k x*(M x*U x)))
    (sd : ∀ x, Separate (a x) (k x*(N x*U x)) (z x) (k x*(M x*U x)))
    (sf : ∀ x, Separate (s x) (M x) (z x) (k x*(M x*U x))) :
    Work Γ (fun x => k x*(M x*U x)) (fun x w =>
      Keeps (z x) (k x*(M x*U x)) (Γ.mem x) w ∧
      PackedRows w (z x) ((D x).route (e x) (allows skip (S x)))) := by
  refine Work.route (e:=fun x => (e x)) (P:=fun x => (allows skip (S x))) ha hz
    hr hk hM hN hU hl hs (fun x => (ht x).1) hd ?_ sd ?_
  · intro x
    have q := st x
    unfold Separate at *
    omega
  intro Y Δ f t j cj cv H
  have q := Flags.test (S:=fun y => S (f y)) (i:=j)
    (fun y => (hm _).retain (H y) (sf _)) (hf t) cj
  exact (Test.constant (skip=true)).or q

end BSV2.RAM
