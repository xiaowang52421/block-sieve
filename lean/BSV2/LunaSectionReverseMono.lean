import BSV2.Dense

/-! A transposed monomial step follows the inverse address permutation.
The base-ring coefficients stay in the transposed expanded matrix. -/
namespace BSV2.RAM.Main.Job.WideJob
open BSV2.SparseCount BSV2.Tensor
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
  {G e : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

noncomputable section

def sectionReverseMono (W : PowerVec R E e) (T : ∀ i, Mono (I i) E) : Row.Step I e R where
  plan := { shear := false, w := fun _ _ => 0, move := fun _ => id,
            mono := (Mono.parallel T).perm.symm }
  act := (Tensor.emit W (.mono T)).act.transpose
  legal := by intro h; cases h
  live := by
    intro x y hx
    have hs := Mono.live T W y x hx
    change x.1 = (Mono.parallel T).perm y.1 at hs
    change y.1 = (Mono.parallel T).perm.symm x.1
    exact (Mono.parallel T).perm.eq_symm_apply.mpr hs.symm

theorem sectionReverseMono_act (W : PowerVec R E e) (T : ∀ i, Mono (I i) E) :
    (sectionReverseMono W T).act = (Tensor.emit W (.mono T)).act.transpose := rfl

end
end BSV2.RAM.Main.Job.WideJob
