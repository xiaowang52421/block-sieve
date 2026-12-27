import BSV2.ListedGridTick
import BSV2.ListedGridBlocks
import BSV2.LunaReachVDenseVolume

/-! Emit one bank of reusable shear pages followed by a rectangular sequence of indexed ticks. The simulation includes all address computations. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid Bank
variable {α : ℝ} [Fact (1<b)] [∀ x i, DecidableEq (J x i)]

def sequenceLength (W : UniformShear b α) (g F V e n : ℕ) :=
  W.bankWords (denseK g V)+n*tickWords g F V e

def tickAt (W : UniformShear b α) (g F V e a i : ℕ) :=
  a+W.bankWords (denseK g V)+i*tickWords g F V e

def Sequence {K : Type} [CommRing K] [Algebra (ZMod b) K] [∀ i, DecidableEq (I i)]
    (W : UniformShear b α) (B : PowerVec (ZMod b) K e)
    (C : Radix.Letters I) (T : ∀ i, ℕ → Sync.Tick K (I i)) (n F a : ℕ) (w : Mem) :=
  W.Pages a (denseK G (total I)) w ∧
    ∀ i<n, TickList B C (fun j => T j i) F (tickAt W G F (total I) e a i) w

theorem sequence_writer (W : UniformShear b α)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1) (v : h.Visible E n P)
    (cn : Calc Γ n) (sn : Short Γ.toFrame n)
    (cf : Calc Γ F) (sf : Short Γ.toFrame F) (hf : ∀ x i, Fintype.card (J x i) ≤ F x)
    (hv : ∀ x, 0<total (J x)) (cv : Calc Γ (fun x => total (J x))) :
    Writer Γ (fun x => total (J x))
      (fun x => sequenceLength W (g x) (F x) (total (J x)) (Q x).natDegree (n x))
      (fun x => Sequence W (E.basis x) (U x) (P x) (n x) (F x)) := by
  have ht : Writer Γ (fun x => total (J x))
      (fun x => n x*tickWords (g x) (F x) (total (J x)) (Q x).natDegree)
      (fun x a w => ∀ i<n x, TickList (E.basis x) (U x) (fun j => P x j i) (F x)
        (a+i*tickWords (g x) (F x) (total (J x)) (Q x).natDegree) w) := by
    refine Writer.blocks hv cn sn (tickWords_calc h.count cf cv E)
      (fun x i => TickList (E.basis x) (U x) (fun j => P x j i) (F x)) ?_
    intro Y Δ f r i ci hi
    exact tick_writer hl hz (v.scope r) ci hi (cf.scope r) (r.short sf)
      (fun y => hf (f y)) (fun y => hv (f y)) (cv.scope r)
  unfold sequenceLength
  intro Y Δ f r s hs he
  exact Writer.append (bank_writer W cv hv h.count h.short) ht hv
    (dense_bank_calc W h.count h.short cv hv) r hs he

end BSV2.RAM.Gen.ListedGrid
