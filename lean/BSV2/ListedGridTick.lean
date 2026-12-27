import BSV2.ListedGridLedger
import BSV2.ListedGridMonoWriter

/-! A tick has a matching directory and one routed multiplication circuit at every output address. Runtime charges both generation passes. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid

def tickWords (g F V e : ℕ) := denseLen g F V+monoWords V e

variable [∀ i, DecidableEq (I i)]

def TickList {K : Type} [CommRing K] [Algebra (ZMod b) K] (B : PowerVec (ZMod b) K e)
    (C : Radix.Letters I) (T : ∀ i, Sync.Tick K (I i)) (F a : ℕ) (w : Mem) :=
  Ledger (Layout.full C (Clock.pairs (fun i => (T i).combine)))
    w (densePos a G F (total I)) ∧
  MonoList B C T (a+denseLen G F (total I)) w

theorem tickWords_calc (cg : Calc Γ g) (cf : Calc Γ F) (cv : Calc Γ R) (E : Ext Γ Q) :
    Calc Γ (fun x => tickWords (g x) (F x) (R x) (Q x).natDegree) :=
  (denseLen_calc cg cf cv).add (cv.mul (dense_stride E).1)

theorem tick_writer [Fact (1<b)] [∀ x i, DecidableEq (J x i)]
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1) (v : h.Visible E n P)
    (ck : Calc Γ k) (hk : ∀ x, k x<n x)
    (cf : Calc Γ F) (sf : Short Γ.toFrame F) (hf : ∀ x i, Fintype.card (J x i) ≤ F x)
    (hv : ∀ x, 0<total (J x)) (cv : Calc Γ (fun x => total (J x))) :
    Writer Γ (fun x => total (J x))
      (fun x => tickWords (g x) (F x) (total (J x)) (Q x).natDegree)
      (fun x => TickList (E.basis x) (U x) (fun i => P x i (k x)) (F x)) :=
  Writer.append (ledger_writer v ck hk cf sf hf hv cv) (mono_writer hl hz v ck hk hv cv)
    hv (denseLen_calc h.count cf cv)

end BSV2.RAM.Gen.ListedGrid
