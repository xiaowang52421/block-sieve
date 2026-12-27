import BSV2.GridRunSampleTypes
import BSV2.AppendixScaleFactorySliceAdjoint
import BSV2.Assigned

/-! Encoding a pack of simultaneous right hand sides and recovering designated coordinates after the sampled calls. Both directions use the same matching and its actual matrix. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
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

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
variable {z : WideJob p d b} {v : Request}

def selectedSites (z : WideJob p d b) (v : Request) (j : ℕ) :=
  Coding.strip (rankAt z) (SparseCount.hits (scores z v) (chunk (axes z) v.width j) (ell z.val.n))

theorem samples_forward (hv : v.adj=false) (Y : Series z v) (j : Fin (samples z v))
    (i : Fin v.groups) (l : Fin z.val.lanes) :
    Slice.lane (answers z v Y j) i l =
      Row.pick (selectedSites z v j.val) ((action z v).mulVec (Slice.lane (Y j) i l)) := by
  change Slice.lane (Slice.result (ambient z) (sectionMatrix z v) (scores z v)
    (chunk (axes z) v.width j.val) (ell z.val.n) v.adj v.rev (Y j)) i l = _
  rw [hv]
  exact Slice.forward ..

theorem samples_adjoint (hv : v.adj=true) (Y : Series z v) (j : Fin (samples z v))
    (i : Fin v.groups) (l : Fin z.val.lanes) :
    Slice.lane (answers z v Y j) i l =
      (action z v).transpose.mulVec (Row.pick (selectedSites z v j.val) (Slice.lane (Y j) i l)) := by
  change Slice.lane (Slice.result (ambient z) (sectionMatrix z v) (scores z v)
    (chunk (axes z) v.width j.val) (ell z.val.n) v.adj v.rev (Y j)) i l = _
  rw [hv]
  exact Slice.adjoint ..

end

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable {z : WideJob p d b} {v : Request}
variable {A : Type} [CommRing A] [Algebra (ZMod (p^(d+1))) A]
  {k r : ℕ} (B : PowerVec (ZMod (p^(d+1))) A r)

def coefficients (D : Fin k → Lot z v) (i : Fin v.groups) (l : Fin z.val.lanes)
    (x : Fin k × Site z) := D x.1 i x.2 l

def coded (e : Fin (samples z v) → A) (D : Fin k → Lot z v) (u : Fin r) : Series z v :=
  fun j i x l => Coding.sampleCode B e (fun t => D t i x l) (j,u)

def extract (Y : Fin r → Series z v) (i : Fin v.groups) (l : Fin z.val.lanes)
    (x : Coding.Scans (samples z v) r (Site z)) := Y x.2.1 x.1 i x.2.2 l

theorem coded_answers (hf : v.adj=false) (e : Fin (samples z v) → A)
    (D : Fin k → Lot z v) (i : Fin v.groups) (l : Fin z.val.lanes) :
    extract (fun u => answers z v (coded B e D u)) i l =
      Coding.scanAll (action z v) (fun j => selectedSites z v j.val)
        (Coding.encodeAll B e (coefficients D i l)) := by
  funext x
  change Slice.lane (answers z v (coded B e D x.2.1) x.1) i l x.2.2 = _
  rw [samples_forward hf]
  rfl

end

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable {z : WideJob p d b} {v : Request}

theorem samples_pair (X Y : Series z v) (i : Fin v.groups) (l : Fin z.val.lanes) :
    ∑ j, BSV2.pairing (Slice.lane (answers z {v with adj:=true} X j) i l) (Slice.lane (Y j) i l) =
    ∑ j, BSV2.pairing (Slice.lane (X j) i l) (Slice.lane (answers z {v with adj:=false} Y j) i l) := by
  refine sum_congr rfl fun j _ => ?_
  exact Slice.dual (ambient z) (sectionMatrix z v) (scores z v)
    (chunk (axes z) v.width j.val) (ell z.val.n) v.rev (X j) (Y j) i l

end

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable {z : WideJob p d b} {v : Request}

def targets (z : WideJob p d b) (v : Request) (β a : ℕ) :=
  Coding.strip (rankAt z) (assigned (scores z v) (ell z.val.n) β a)

theorem samples_distinct {a β : ℕ} (ha : 1 ≤ a) (hw : v.width=2^a)
    (o : ↥(targets z v β a)) :
    ∃ J : Fin (need (ell z.val.n) β v.width) → Fin (samples z v),
      Function.Injective J ∧ ∀ k, o.val ∈ selectedSites z v (J k).val := by
  unfold samples selectedSites
  rw [hw]
  exact Coding.distinct_samples (scores z v) ha o

theorem samples_exact {a β : ℕ} (ha : 1 ≤ a) (hw : v.width=2^a) (hf : v.adj=false)
    (o : ↥(targets z v β a)) :
    ∃ J : Fin (need (ell z.val.n) β v.width) → Fin (samples z v),
      Function.Injective J ∧ ∀ (Y : Series z v) (i : Fin v.groups) (l : Fin z.val.lanes) k,
        Slice.lane (answers z v Y (J k)) i l o.val =
          (action z v).mulVec (Slice.lane (Y (J k)) i l) o.val := by
  obtain ⟨J,hJ,ho⟩ := samples_distinct ha hw o
  refine ⟨J,hJ,fun Y i l k => ?_⟩
  rw [samples_forward hf]
  exact ite_eq_left (ho k)

end

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable {z : WideJob p d b} {v : Request}
variable {A : Type} [CommRing A] [Algebra (ZMod (p^(d+1))) A]
  {k r : ℕ} (B : PowerVec (ZMod (p^(d+1))) A r)

theorem recover_answers {a β : ℕ} (ha : 1 ≤ a) (hw : v.width=2^a) (hf : v.adj=false)
    (hr : 0 < r) {e : Fin (samples z v) → A} (he : Coding.Separated e) :
    ∃ J : ↥(targets z v β a) → Fin (need (ell z.val.n) β v.width) → Fin (samples z v),
      (∀ o, Function.Injective (J o)) ∧
      ∀ (D : Fin (need (ell z.val.n) β v.width) → Lot z v) (i : Fin v.groups)
        (l : Fin z.val.lanes) o t,
        Coding.recovery B hr e (targets z v β a) J
          (extract (fun u => answers z v (coded B e D u)) i l) (o,t) =
          (action z v).mulVec (Slice.lane (D t) i l) o.val := by
  choose J hinj hit using fun o : ↥(targets z v β a) => samples_distinct ha hw o
  refine ⟨J,hinj,fun D i l o t => ?_⟩
  rw [coded_answers B hf]
  exact Coding.recovery_spec B hr he (action z v) (fun j => selectedSites z v j.val)
    (targets z v β a) J hinj hit (coefficients D i l) (o,t)

end

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable {z : WideJob p d b} {v : Request}
variable {r : ℕ}

def merge (Y : Fin r → Series z v) : Series z (v.expand r) :=
  fun j i => Y (finProdFinEquiv.symm i).1 j (finProdFinEquiv.symm i).2

def separate (Y : Series z (v.expand r)) (u : Fin r) : Series z v :=
  fun j i => Y j (finProdFinEquiv (u,i))

theorem separate_merge (Y : Fin r → Series z v) : separate (merge Y) = Y := by
  funext u j i
  simp only [separate,merge,Equiv.symm_apply_apply]

theorem answers_merge (Y : Fin r → Series z v) :
    answers z (v.expand r) (merge Y) = merge (fun u => answers z v (Y u)) := by
  funext j i
  change Slice.result (ambient z) (sectionMatrix z v) (scores z v)
    (chunk (axes z) v.width j.val) (ell z.val.n) v.adj v.rev (merge Y j) i =
    Slice.result (ambient z) (sectionMatrix z v) (scores z v)
    (chunk (axes z) v.width j.val) (ell z.val.n) v.adj v.rev
      (Y (finProdFinEquiv.symm i).1 j) (finProdFinEquiv.symm i).2
  unfold Slice.result
  split <;> rfl

end

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable {z : WideJob p d b} {v : Request}
variable {A : Type} [CommRing A] [Algebra (ZMod (p^(d+1))) A]
  {k r : ℕ} (B : PowerVec (ZMod (p^(d+1))) A r)

theorem recover_merged {a β : ℕ} (ha : 1 ≤ a) (hw : v.width=2^a) (hf : v.adj=false)
    (hr : 0 < r) {e : Fin (samples z v) → A} (he : Coding.Separated e) :
    ∃ J : ↥(targets z v β a) → Fin (need (ell z.val.n) β v.width) → Fin (samples z v),
      (∀ o, Function.Injective (J o)) ∧
      ∀ (D : Fin (need (ell z.val.n) β v.width) → Lot z v) (i : Fin v.groups)
        (l : Fin z.val.lanes) o t,
        Coding.recovery B hr e (targets z v β a) J
          (extract (separate (answers z (v.expand r) (merge (coded B e D)))) i l) (o,t) =
          (action z v).mulVec (Slice.lane (D t) i l) o.val := by
  obtain ⟨J,hinj,H⟩ := recover_answers (β:=β) (z:=z) B ha hw hf hr he
  refine ⟨J,hinj,fun D i l o t => ?_⟩
  rw [answers_merge,separate_merge]
  exact H D i l o t

end

end WideJob
end

end BSV2.RAM.GridRun.Job
