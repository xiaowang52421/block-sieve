import BSV2.ListedGridRow
import BSV2.LunaScaleVDenseMonoFull

/-! The generated linear rows use the physical source address and do not refer to the input matrix when applied. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

def loc (C : Radix.Letters I) (e t : ℕ) (y : Address I) :=
  t+(Radix.code C y).val*stride e

def monoWords (V e : ℕ) := V*stride e

variable {K : Type} [CommRing K] [Algebra (ZMod b) K]
  {B : PowerVec (ZMod b) K e} {C : Radix.Letters I}
  {T : ∀ i, Sync.Tick K (I i)} {a : ℕ} {w : Mem}

def MonoList (B : PowerVec (ZMod b) K e) (C : Radix.Letters I)
    (T : ∀ i, Sync.Tick K (I i)) (a : ℕ) (w : Mem) :=
  ∀ y, Row B C T y (loc C e a y) w

def wire (C : Radix.Letters I) (r : ℕ) (j : Fin e) : Option (Address I × Fin e) :=
  if hr : r < Fintype.card (Address I) then some ((Radix.code C).symm ⟨r,hr⟩,j) else none

noncomputable def applyMono (b e : ℕ) (C : Radix.Letters I) (a : ℕ) (w : Mem)
    (v : Address I × Fin e → ZMod b) (p : Address I × Fin e) :=
  let j := loc C e a p.1
  rowMap b e (j+1) w (wires (wire C (w j)) v) p.2

variable [∀ i, DecidableEq (I i)]

theorem MonoList.action (h : MonoList B C T a w) :
    applyMono b e C a w =
      (B.expandMatrix (product (factors (.mono (fun i => (T i).asMono))))).mulVec := by
  let M := fun i => (T i).asMono
  let L := fun y => rowMap b e (loc C e a y+1) w
  have hh : ∀ y v, L y v =
      B.encode ((Mono.parallel M).scale y * B.decode v) := fun y => (h y).2.1
  rw [show product (factors (.mono M)) = (Mono.parallel M).op from Mono.parallel_op M,
    ← VDense.monoRows_eq B _ L hh]
  funext v p
  change rowMap _ _ _ _ (wires (wire C (w (loc C e a p.1))) v) p.2 = _
  rw [(h p.1).1]
  let y := fun i => (T i).src (p.1 i)
  have hw : wires (wire C (Radix.code C y).val) v = fun j => v (y,j) := by
    funext j
    simp only [wires,wire,dite_eq_left (Radix.code C y).isLt,read_some]
    exact congrArg (fun u => v (u,j)) ((Radix.code C).symm_apply_apply y)
  rw [hw]
  rfl

theorem MonoList.cost (h : MonoList B C T a w) :
    Feasible (applyMono b e C a w) (Fintype.card (Address I)*rowCount e) := by
  rw [h.action]
  exact VDense.monoPiece_full B (fun i => (T i).asMono)
    (fun y => rowMap b e (loc C e a y+1) w)
    (fun y => (h y).2.1) (fun y => (h y).2.2.1)

end BSV2.RAM.Gen.ListedGrid
