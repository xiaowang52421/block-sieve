import BSV2.GenTickSpan

/-! Address a batch of fibres using a truncated interval of ordinals.
The free remainder of every batch is returned intact. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

def reach (l j : ℕ) := min (j*(l/16)) l

theorem reach_bound (l j : ℕ) :
    reach l j ≤ reach l (j+1) ∧ reach l (j+1) ≤ l ∧
      (reach l (j+1) - reach l j)*16 ≤ l := by
  unfold reach
  rw [Nat.succ_mul]
  omega

theorem reach_all (l : ℕ) (h : 16≤l) : reach l 31 = l := by
  unfold reach
  omega

theorem Calc.reach {j : A → ℕ} (cl : Calc Γ m) (cj : Calc Γ j) :
    Calc Γ (fun x => Gen.reach (m x) (j x)) :=
  (cj.mul (cl.quot (.const 16) (fun _ => by decide))).min cl

theorem Room.span [Fact (1<b)] (h : Room D E n (fun x => 16*D.size x) F)
    (cm : Calc Γ m) (sm : Short Γ.toFrame m) {a k : A → ℕ}
    (ca : Calc Γ a) (ck : Calc Γ k) (le : ∀ x, a x+k x≤m x) (hc : ∀ x, k x*16 ≤ m x) :
    Tape ((Book.fin cm sm).prod D) E n
      (fun x => onEmbed (spanAt (I x) (a x) (le x)) (Sync.copies (F x))) := by
  let S := Book.fin ck (sm.mono fun x => (Nat.le_add_left _ _).trans (le x))
  let V := Book.fin cm sm
  apply h.copies S (V.prod D) _ (r:=fun x => spanAt (I x) (a x) (le x))
  · intro B Δ f t i hi
    have hi' : ((S.scope t).prod (D.scope t)).Known i := hi
    have u : (V.scope t).Known (fun y => (spanAt (I (f y)) (a (f y)) (le (f y)) (i y)).1) :=
      (ca.scope t).add hi'.fst.calc
    exact u.pair hi'.snd
  intro x
  exact (Nat.mul_assoc _ _ _).symm.trans_le (Nat.mul_le_mul_right (D.size x) (hc x))

end BSV2.RAM.Gen
