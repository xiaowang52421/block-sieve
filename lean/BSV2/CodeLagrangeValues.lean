import BSV2.CodeLagrangeBuild

/-! Each new root is made zero without changing the value at the chosen node. -/
namespace BSV2.Coding.Lagrange
open Polynomial Finset Matrix
noncomputable section
variable {A : Type} [CommRing A] {k t : ℕ} {z : Fin k → A} {i j : Fin k}

theorem eval_extend (x y a : A) (f : A[X]) :
    (extend x y f).eval a = Ring.inverse (x-y)*((a-y)*f.eval a) := by
  simp only [extend,eval_mul,eval_C,eval_sub,eval_X]

theorem diagonal (hz : Separated z) (i : Fin k) (ht : t ≤ k) :
    (col z i t).eval (z i)=1 := by
  induction t with
  | zero => simp [col]
  | succ t ih =>
    have hk : t<k := ht
    specialize ih hk.le
    rw [step hk]
    split
    · exact ih
    next h =>
      have u := hz i ⟨t,hk⟩ (fun e => h (congrArg Fin.val e))
      rw [eval_extend,ih,mul_one,Ring.inverse_mul_cancel _ u]

theorem off (hne : j≠i) (hj : j.val<t) (ht : t≤k) :
    (col z i t).eval (z j)=0 := by
  induction t with
  | zero => omega
  | succ t ih =>
    have hk : t<k := ht
    rw [step hk]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with h|h
    · have he : j=⟨t,hk⟩ := Fin.ext h
      have hi : i.val≠t := fun e => hne (Fin.ext (h.trans e.symm))
      rw [ite_eq_right hi,eval_extend,he,sub_self,zero_mul,mul_zero]
    specialize ih h hk.le
    split
    · exact ih
    rw [eval_extend,ih,mul_zero,mul_zero]

end

end BSV2.Coding.Lagrange
