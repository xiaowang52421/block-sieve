import BSV2.AppendixShearTable
import BSV2.Descent

/-! One fixed block of base-ring gates replaces one extension gate.
The terminal gate numbers are independent of the two coefficients. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {c d : ℕ}

abbrev Legs (c : ℕ) := Fin c ⊕ Fin c

structure ScalarBlock (R E : Type) (c d : ℕ) where
  gate : E → E → Fin d → Gate R (Legs c ⊕ ℕ)
  final : Fin c → Fin d

namespace ScalarBlock

def localDAG (H : ScalarBlock R E c d) (a b : E) : DAG R (Legs c) (Fin c) :=
  ⟨d,H.gate a b,fun i => some (.inr (H.final i).val)⟩

def Good (H : ScalarBlock R E c d) (B : PowerVec R E c) :=
  ∀ a b, (H.localDAG a b).Good (fun x =>
    B.encode (a*B.decode (x ∘ Sum.inl) + b*B.decode (x ∘ Sum.inr)))

def digits (c : ℕ) := c*(c+c)

def tail (i : Fin c) : Fin (digits c) :=
  finProdFinEquiv (i,⟨c+c-1,by have := i.isLt;omega⟩)

def coeff (B : PowerVec R E c) (a b : E) : Matrix (Fin c) (Legs c) R :=
  Matrix.of fun i => Sum.elim (B.rho a i) (B.rho b i)

def scalar (B : PowerVec R E c) : ScalarBlock R E c (digits c) where
  gate a b := (dense (Equiv.refl _) finSumFinEquiv (coeff B a b)).gate
  final := tail

theorem scalar_eq (B : PowerVec R E c) (a b : E) :
    (scalar B).localDAG a b = dense (Equiv.refl _) finSumFinEquiv (coeff B a b) := by
  refine congrArg (fun o => DAG.mk (digits c) ((scalar B).gate a b) o) ?_
  funext i
  have h : c+c ≠ 0 := by have := i.isLt;omega
  simp only [scalar,tail,dense,DAG.post,scatter,Jump.prod,idJump,constantJump,
    Function.comp_apply,pairOpt,finalDigit,dite_eq_right h,Option.bind_some,Option.map_some,
    pointer,prodCode,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    Equiv.apply_symm_apply]

theorem scalar_good (B : PowerVec R E c) : (scalar B).Good B := by
  intro a b
  rw [scalar_eq]
  refine (dense_good (Equiv.refl _) finSumFinEquiv (coeff B a b)).congr ?_
  intro x i
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,PowerVec.encode_add]
  exact congrArg₂ (· + ·) (B.rho_apply a (x ∘ Sum.inl) i) (B.rho_apply b (x ∘ Sum.inr) i)

end ScalarBlock
end BSV2.Appendix.Gen
