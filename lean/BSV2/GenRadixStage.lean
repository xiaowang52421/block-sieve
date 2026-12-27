import BSV2.GenTickCycles

/-! An iterative description of the radix recursion. The long
coordinate is the high digit and the untreated suffix is the low digit. -/
namespace BSV2.RAM.Gen.Radix
open Sync
variable {m l n s k : ℕ} {T : Type} [CommRing T]

def zip (h : m*s=n) : (Fin s × Fin m) ≃ Fin n :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr h))

theorem zip_val (h : m*s=n) (b : Fin s) (a : Fin m) :
    (zip h (b,a)).val = b.val+s*a.val := rfl

theorem split_zip (h : m*l*s=n) (b : Fin s) (a : Fin m) (i : Fin l) :
    zip ((Nat.mul_assoc m l s).symm.trans h) (finProdFinEquiv (i,b),a) =
      zip h (b,finProdFinEquiv (a,i)) := by
  apply Fin.ext
  change b.val+s*i.val+l*s*a.val = b.val+s*(i.val+l*a.val)
  ring

def initialAxes (h : m*s=n) (z : T) : Endo T (Fin n) :=
  along (zip h) (copies (dft m (z^s)))

theorem initialAxes_at (h : m*s=n) (z : T) (a : Fin n → T) (b : Fin s) (i : Fin m) :
    initialAxes h z a (zip h (b,i)) = dft m (z^s) (fun r => a (zip h (b,r))) i := by
  rw [initialAxes,along,Equiv.symm_apply_apply]
  rfl

def up (m l : ℕ) (z : T) : Endo T (Fin (m*l)) :=
  fun a r => copies (dft l (z^m))
    (fun i : Fin m × Fin l => z^(i.1.val*i.2.val)*a (finProdFinEquiv i)) (peel m l r)

def step (h : m*l*s=n) (z : T) : Endo T (Fin n) :=
  along (zip h) (copies (up m l (z^s)))

theorem step_at (h : m*l*s=n) (z : T) (a : Fin n → T) (b : Fin s) (i : Fin (m*l)) :
    step h z a (zip h (b,i)) = up m l (z^s) (fun r => a (zip h (b,r))) i := by
  rw [step,along,Equiv.symm_apply_apply]
  rfl

theorem advance (h : m*l*s=n) (hm : 0<m) (z : T) (hz : z^n=1) :
    initialAxes h z = step h z ∘ initialAxes ((Nat.mul_assoc m l s).symm.trans h) z := by
  funext a j
  obtain ⟨⟨b,i⟩,rfl⟩ := (zip h).surjective j
  have phase : (z^s)^(m*l)=1 := by rw [← pow_mul,Nat.mul_comm,h,hz]
  rw [initialAxes_at,Function.comp_apply,step_at,← stage_exact hm _ phase]
  unfold stage up
  have e (t : Fin m × Fin l) :
      along (Equiv.prodComm (Fin l) (Fin m)) (copies (dft m ((z^s)^l)))
        ((fun r => a (zip h (b,r))) ∘ finProdFinEquiv) t =
      initialAxes ((Nat.mul_assoc m l s).symm.trans h) z a (zip h (b,finProdFinEquiv t)) := by
    obtain ⟨a₁,i₁⟩ := t
    rw [← split_zip h b a₁ i₁,initialAxes_at,← pow_mul,Nat.mul_comm s l]
    simp only [split_zip h]
    rfl
  simp only [e]

end BSV2.RAM.Gen.Radix
