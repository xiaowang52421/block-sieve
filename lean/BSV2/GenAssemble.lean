import BSV2.GenPolynomialCode

/-! All factors are processed from right to left. The state record has
at most D+2 words irrespective of the product of the factors. -/
namespace BSV2.RAM.Gen
open Polynomial Appendix.Gen.Emit Seed
variable {A : Type} {Γ : Scope A} {p : ℕ} [Fact p.Prime] {D W : A → ℕ} {s : A → List ℕ}

theorem Ext.fixed (Q : (ZMod p)[X]) (hm : Q.Monic) (hp : 0<Q.natDegree) :
    Ext Γ (fun _ => Q) := by
  refine ⟨fun _ => hm,fun _ => hp,.const _,.const _,?_⟩
  intro B Δ f _ i ci hi
  have H (d : ℕ) {C : Type} {Θ : Scope C} {j : C → ℕ} (cj : Calc Θ j)
      (hj : ∀ z, j z<d) : Calc Θ (fun z => (Q.coeff (j z)).val) := by
    induction d generalizing C with
    | zero => exact (Calc.const 0).congr fun z => False.elim (Nat.not_lt_zero _ (hj z))
    | succ n ih =>
      apply (cj.test (.const n)).cases
      · intro V Ξ g _ hl
        exact (Calc.const (Q.coeff n).val).congr fun z => by simp only [hl]
      intro V Ξ g q hl
      exact ih (cj.scope q) (fun z => by have := hl z; have := hj (g z); omega)
  exact H _ ci hi

theorem x_one (p : ℕ) [Fact p.Prime] :
    (X-1 : (ZMod p)[X]).Monic ∧ (X-1 : (ZMod p)[X]).natDegree=1 := by
  rw [← C_1 (R:=ZMod p)]
  exact ⟨monic_X_sub_C _,natDegree_X_sub_C _⟩

theorem assemble_bounds (D : ℕ) (s : List ℕ) :
    (assemble p D s).Monic ∧ 0<(assemble p D s).natDegree ∧
      (assemble p D s).natDegree ≤ D+1 := by
  cases s with
  | nil =>
    rw [assemble,(x_one p).2]
    exact ⟨(x_one p).1,Nat.one_pos,Nat.succ_pos _⟩
  | cons q s =>
    rw [assemble]
    refine ⟨(monicOf_ok ..).1,?_,next_bound ..⟩
    unfold Seed.next Seed.polynomial
    dsimp only
    rw [(monicOf_ok ..).2]
    exact Nat.succ_pos _

theorem Seq.assemble (p : ℕ) [Fact p.Prime] (l : Seq Γ s)
    (cd : Calc Γ D) (hd : Short Γ.toFrame D) (hw : Short Γ.toFrame W)
    (hs : ∀ x a, a ∈ s x → 0<a ∧ a ≤ W x) :
    Ext Γ (fun x => Seed.assemble p (D x) (s x)) := by
  let F x i := Seed.assemble p (D x) ((s x).drop ((s x).length-i))
  have h : Ext Γ (fun x => F x (s x).length) := by
    apply Ext.loop (F:=F) l.length l.small (cd.add (.const 1)) (hd.add (.const 1))
      (fun _ _ _ => assemble_bounds ..)
    · simp only [F,Nat.sub_zero,List.drop_length,Seed.assemble]
      exact Ext.fixed _ (x_one p).1 (by rw [(x_one p).2]; decide)
    intro B Δ f t i ci hi E
    let j y := (s (f y)).length-(i y+1)
    have cj : Calc Δ j := (l.length.scope t).sub (ci.add (.const 1))
    have hj y : j y < (s (f y)).length := Nat.sub_lt (Nat.zero_lt_of_lt (hi y)) (Nat.succ_pos _)
    have hc y := hs _ _ (item_mem (hj y))
    have l' := (l.scope t).drop ((l.length.scope t).sub ci)
    have H := E.next (cd.scope t) (t.short hd) l' (t.short hw)
      (fun _ _ ha => (hs _ _ (List.mem_of_mem_drop ha)).2)
      ((l.scope t).get cj hj) (fun y => (hc y).1) ((t.short hw).mono fun y => (hc y).2)
    have he y : F (f y) (i y+1) =
        Seed.next (F (f y) (i y)) (D (f y))
          ((s (f y)).drop ((s (f y)).length-i y)).prod (item (s (f y)) (j y)) := by
      have he' : j y+1=(s (f y)).length-i y := by unfold j; have := hi y; omega
      change Seed.assemble p (D (f y)) ((s (f y)).drop (j y))=_
      rw [List.drop_eq_getElem_cons (hj y),he',Seed.assemble,item_at (hj y)]
    simp_rw [he]
    exact H
  simpa only [F,Nat.sub_self,List.drop_zero] using h

end BSV2.RAM.Gen
