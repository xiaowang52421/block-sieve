import BSV2.GenGroupCRT

/-! Compute the two labels of a peeled product axis by reduction. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}

namespace Bundle

noncomputable def letters (M : ∀ x, Moduli (I x) (N x))
    (c : Calc Γ N) (s : Short Γ.toFrame N) : Book Γ (fun x => (M x).Index) :=
  ⟨N,fun x => (M x).crt.symm,c,s⟩

theorem peel (M : ∀ x, Moduli (I x) (N x))
    (c : Calc Γ N) (s : Short Γ.toFrame N) (i : ∀ x, I x)
    (cq : Calc Γ (fun x => (M x).q (i x))) (sq : Short Γ.toFrame (fun x => (M x).q (i x))) :
    let ct := c.quot cq (fun x => ((M x).prime (i x)).pos)
    let st := s.mono (fun x => Nat.div_le_self (N x) ((M x).q (i x)))
    let U := letters (fun x => tail (M x) (i x)) ct st
    let D := Book.fin cq sq
    (letters M c s).Sends (U.prod D)
      (fun x => peelAxis (fun j => Fin ((M x).q j)) (i x)) := by
  intro ct st U D B Δ f t z hz
  have u : (U.scope t).Known (fun y => (peelAxis (fun j => Fin ((M (f y)).q j))
      (i (f y)) (z y)).1) := by
    apply (hz.calc.rem (ct.scope t) (fun y => pos (tail (M (f y)) (i (f y))))).congr
    intro y
    exact (encode_sub (M (f y)) (Function.Embedding.subtype _)
      (erase_total _ (i (f y))) (z y)).symm
  have v : (D.scope t).Known (fun y => z y (i (f y))) := by
    apply (hz.calc.rem (cq.scope t) (fun y => ((M (f y)).prime (i (f y))).pos)).congr
    intro y
    exact congrArg Fin.val (congrFun ((M (f y)).crt.apply_symm_apply (z y)) (i (f y)))
  exact u.pair v

end Bundle

end BSV2.RAM.Gen
