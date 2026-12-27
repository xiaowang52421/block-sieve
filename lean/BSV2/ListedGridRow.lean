import BSV2.LunaReachNetRow
import BSV2.LunaMovesVDense
import BSV2.GenGridMatching
import BSV2.LunaSectionVDenseAddresses

/-! Generate one row of the monomial half of a synchronized layer. The first word routes the data, and the remaining words describe an extension-field scalar circuit. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

def stride (e : ℕ) := 1+rowLength e

def Row {K : Type} [CommRing K] [Algebra (ZMod b) K]
    (B : PowerVec (ZMod b) K e) (C : Radix.Letters I)
    (T : ∀ i, Sync.Tick K (I i)) (y : Address I) (a : ℕ) (w : Mem) : Prop :=
  w a = (Radix.code C (fun i => (T i).src (y i))).val ∧
    (∀ v, rowMap b e (a+1) w v = B.encode ((∏ i, (T i).scale (y i)) * B.decode v)) ∧
    Feasible (rowMap b e (a+1) w) (rowCount e) ∧
    (rowNet b e (a+1) w).run = rowMap b e (a+1) w ∧
    (rowNet b e (a+1) w).size ≤ rowCount e

theorem dense_stride (E : Ext Γ Q) :
    DenseValue Γ (fun x => stride (Q x).natDegree) :=
  (DenseValue.const 1).add (dense_row ⟨E.degree,E.small⟩)

theorem write_row [Fact (1<b)] (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (v : h.Visible E n P) (ck : Calc Γ k) (hk : ∀ x, k x<n x)
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (J x))))
    {Y : ∀ x, Address (J x)} (hy : h.Point Y) :
    Strip Γ (fun x => stride (Q x).natDegree)
      (fun x => Row (E.basis x) (U x) (fun i => P x i (k x)) (Y x)) :=
  (Strip.one (hy.tickSourceNumber v ck hk hw)).append (extension_net_strip hl hz (hy.tickScale v ck hk))

end BSV2.RAM.Gen.ListedGrid
