import BSV2.AppendixScaleInPlace

/-! An arbitrary number of full groups. The row order is group,
grid address, then power-basis coordinate. The same lemma works for
any in-place operator with a disjoint scratch interval. -/
namespace BSV2.Appendix.Product.Machine.Scale
open Finset RAM RAM.Expr RAM.Planes Tensor ShortCost
variable {b B L U l N n k a d p t u h r q w j i F G : ℕ}
  {m s v z : Mem} {P : Polynomial (ZMod b)}
variable {E X : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {T : Mono X E} {C : X ≃ Fin N}
  {A : X × Fin U → V b L}

open BSV2.Appendix.Gen.Emit
variable {D F₁ : Fin k → X × Fin U → V b L} {e : Expr} {body : Cmd}


def Groups (C : X ≃ Fin N) (m : Mem) (u : ℕ) (D : Fin k → X × Fin U → V b L) :=
  ∀ i : Fin k, Data C m (u+i.val*(N*U)) (D i)

theorem Data.retain (hx : Data C m u A)
    (hr : ∀ i, u ≤ i → i<u+N*U → v i=m i) : Data C v u A := by
  intro i j
  have := row_end u C i U
  rw [hr _ (by omega) (by omega)]
  exact hx i j

theorem Groups.retain (hx : Groups C m u D)
    (hr : ∀ i, u ≤ i → i<u+k*(N*U) → v i=m i) : Groups C v u D := by
  intro i
  have h := row_end u (Equiv.refl (Fin k)) i (N*U)
  change u+i.val*(N*U)+N*U≤u+k*(N*U) at h
  exact (hx i).retain (fun j hj hj' => hr j (by omega) (by omega))

theorem next_le (u q : ℕ) (i : Fin k) : u+i.val*q+q≤u+k*q :=
  row_end _ (Equiv.refl (Fin k)) i q

theorem batch (hn : Runs m s B t k e) (hx : Groups C m u D) (hu : u+k*(N*U)≤h)
    (step : ∀ i : Fin k, ∀ v, (∀ j, j<u → v j=m j) → Data C v (u+i.val*(N*U)) (D i) →
      ∃ w, Cmd.Runs v (push s i.val) B n w body ∧
        Bank.Protect h q (u+i.val*(N*U)) (N*U) v w ∧
        Data C w (u+i.val*(N*U)) (F₁ i)) :
    ∃ v, Cmd.Runs m s B (t+(2+k*(n+3))) v (.repeatN e body) ∧
      Bank.Protect h q u (k*(N*U)) m v ∧ Groups C v u F₁ := by
  let J (j : ℕ) (v : Mem) := Bank.Protect h q u (j*(N*U)) m v ∧
    ∀ i : Fin k, i.val<j → Data C v (u+i.val*(N*U)) (F₁ i)
  have init : J 0 m := ⟨fun _ _ _ => rfl,fun _ h => by omega⟩
  have next (j : ℕ) (hj : j<k) (v : Mem) (hv : J j v) :
      ∃ w, Cmd.Runs v (push s j) B n w body ∧ J (j+1) w := by
    let i : Fin k := ⟨j,hj⟩
    have h₁ := next_le u (N*U) i
    change u+j*(N*U)+N*U≤u+k*(N*U) at h₁
    have hi : Data C v (u+j*(N*U)) (D i) :=
      (hx i).retain (fun r hr hr' => hv.1 _ (Or.inl (by change r<u+j*(N*U)+N*U at hr';omega))
        (Or.inr hr))
    obtain ⟨w,hw,kw,hy⟩ := step i v (fun r hr => hv.1 r (Or.inl (by omega)) (Or.inl hr)) hi
    change Bank.Protect h q (u+j*(N*U)) (N*U) v w at kw
    refine ⟨w,hw,?_,?_⟩
    · intro r hr hr'
      rw [Nat.succ_mul] at hr'
      rw [kw _ hr (by omega),hv.1 _ hr (by omega)]
    intro d hd
    by_cases he : d.val=j
    · rw [show d=i from Fin.ext he]
      exact hy
    have hl := Nat.mul_le_mul_right (N*U) (show d.val+1≤j by omega)
    rw [Nat.succ_mul] at hl
    exact (hv.2 d (by omega)).retain (fun r _ hr =>
      kw _ (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨v,hv,hk,hy⟩ := Cmd.repeat_const hn J init next
  exact ⟨v,hv,hk,fun i => hy i i.isLt⟩

end BSV2.Appendix.Product.Machine.Scale
