import BSV2.AppendixGridAmortized

/-!
Compact rows in physical address order and cube rows in execution
order. Unselected sites have no memory obligation. A complete cube
is read from one contiguous interval even when its original sites
were arbitrarily far apart.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}

def order (D : Layout I) (p : Bool) : D.Site → Fin D.V :=
  if p then D.pack else D.index

def Row (D : Layout I) (p : Bool) (m : Mem) (a : ℕ) (z : Address I → V b L) :=
  ∀ x : D.Site, Rep (z x.val) (m (a+(order D p x).val))

theorem order_injective (D : Layout I) (p : Bool) : Function.Injective (order D p) := by
  cases p with
  | false => exact D.index_bijective.1
  | true => exact D.pack_bijective.1

theorem Row.transfer (h : Row D p m a z) (he : ∀ i < D.V, w (a+i)=m (a+i)) :
    Row D p w a z := by
  intro x
  rw [he _ (Fin.isLt _)]
  exact h x

theorem Row.faces :
    Row D true m a z ↔ ∀ j : D.Node,
      Loaded (cubeCode (dim D.pairs j.val)) m (a+D.offset j.val) (face D.pairs j.val z) := by
  constructor
  · intro h j g
    obtain ⟨v,rfl⟩ := (positions D.pairs j.val).surjective g
    have hv : Rep (z (D.site j v).val) (m (a+(D.pack (D.site j v)).val)) := h (D.site j v)
    rw [D.position_site,← Nat.add_assoc] at hv
    rw [face,Equiv.symm_apply_apply]
    exact hv
  · intro h x
    rw [← D.recovers x]
    let j := D.node x
    let v : Bits D.pairs j.val := (cubes D.pairs x.val).2
    change Rep (z (D.site j v).val) (m (a+(D.pack (D.site j v)).val))
    rw [D.position_site,← Nat.add_assoc]
    have hv := h j (positions D.pairs j.val v)
    rw [face,Equiv.symm_apply_apply] at hv
    exact hv

def Packed (D : Layout I) (m : Mem) (a : ℕ) (x : Coding.Cell I e → V b L) :=
  ∀ j : Fin e, Row D false m (a+j.val*D.V) (fun y => x (y,j))

theorem Packed.atSite {x : Coding.Cell I e → V b L} (h : Packed D m a x)
    (j : Fin e) (u : D.Site) :
    Rep (x (u.val,j)) (m (a+j.val*D.V+(D.index u).val)) := h j u

theorem Packed.transfer {x : Coding.Cell I e → V b L} (h : Packed D m a x)
    (he : ∀ i < e*D.V, w (a+i)=m (a+i)) : Packed D w a x := by
  intro j
  apply (h j).transfer
  intro i hi
  have hj : j.val*D.V+D.V ≤ e*D.V := (Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ j.isLt)
  rw [Nat.add_assoc,he _ (by omega)]

end BSV2.Appendix.Gen.Emit.Grid
