import BSV2.RAMBatchAccess

/-! Move between two site orderings, with an optional mask tested on the source
or the destination. Each loop iteration handles exactly one packed word. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
open Appendix.Product.Machine.Scale (Groups)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a z k N M U : X → ℕ}

variable {D : ∀ x, Rows b (L x) (k x) (M x) (U x)}
  {e : ∀ x, Fin (N x) ≃ Fin (M x)} {r : X → ℕ}
  {P : ∀ x, Fin (N x) → Prop} [∀ x, DecidablePred (P x)]

def Rows.route {k L U M N : ℕ} (D : Rows b L k M U) (e : Fin N ≃ Fin M)
    (P : Fin N → Prop) [DecidablePred P] : Rows b L k N U :=
  fun i j => if P j.1 then D i (e j.1,j.2) else 0

theorem Work.route (ha : Frozen Γ a) (hz : Frozen Γ z) (hr : Frozen Γ r)
    (hk : Quick Γ k) (hN : Frozen Γ N) (hM : Frozen Γ M) (hU : Frozen Γ U)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (ht : ∀ x, AddrTable (Γ.mem x) (r x) (e x))
    (hd : ∀ x, PackedRows (Γ.mem x) (a x) (D x))
    (st : ∀ x, Separate (r x) (N x) (z x) (k x*(N x*U x)))
    (sd : ∀ x, Separate (a x) (k x*(M x*U x)) (z x) (k x*(N x*U x)))
    (test : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃j : ∀ y, Fin (N (f y))⦄, Quick Δ (fun y => (j y).val) →
      Quick Δ (fun y => (e (f y) (j y)).val) →
      (∀ y, Keeps (z (f y)) (k (f y)*(N (f y)*U (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      Test Δ (fun y => P (f y) (j y))) :
    Work Γ (fun x => k x*(N x*U x)) (fun x w =>
      Keeps (z x) (k x*(N x*U x)) (Γ.mem x) w ∧
      PackedRows w (z x) ((D x).route (e x) (P x))) := by
  refine Work.rows hz hk hN hU ?_
  intro Y Δ f t i j l ci cj cl H
  have ck := AddrTable.read (i:=j) (e:=fun y => e (f y)) (hr t) (hM t).wide cj
    (fun y => (ht _).retain (H y) (st _))
  have v := PackedRows.read (D:=fun y => D (f y)) (i:=i) (j:=fun y => e (f y) (j y)) (l:=l)
    (ha t) (hM t) (hU t) (t.wide hs) ci ck cl (fun y => (hd _).retain ((sd _).keep (H y)))
  exact PackedQuery.guard (test t (j:=j) cj ck H) v (hl t) (t.wide hs)

end BSV2.RAM
