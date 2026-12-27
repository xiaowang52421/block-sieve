import BSV2.GenTickSpace

/-! Recover a borrowed disjoint bank. Its initial contents may be
arbitrary, and the assignment of both banks is uniform. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {c : A → ℕ}

theorem Room.release (h : Room (D.sum U) E n c (fun x => either (F x) id))
    (hc : ∀ x, D.size x+U.size x ≤ c x) : Room D E n c F := by
  intro K V hv r hr
  obtain ⟨s,hs,e⟩ := hr.spare (r:=r) U (fun x => (hc x).trans (hv x))
  let l x := divide (r x) (s x) (e x)
  apply (h V hv (r:=l) (hr.join hs)).congr
  intro x a w
  by_cases hj : ∃ i, r x i=w
  · obtain ⟨i,rfl⟩ := hj
    rw [embed_at (r x)]
    exact embed_at (l x) _ a (.inl i)
  rw [embed_off (r x) _ _ (not_exists.mp hj)]
  by_cases ht : ∃ j, s x j=w
  · obtain ⟨j,rfl⟩ := ht
    exact embed_at (l x) _ a (.inr j)
  apply embed_off
  rintro (i|j)
  · exact not_exists.mp hj i
  exact not_exists.mp ht j

theorem Book.Values.join {v : ∀ x, I x → AdjoinRoot (Q x)}
    {w : ∀ x, J x → AdjoinRoot (Q x)} (hv : D.Values E v) (hw : U.Values E w) :
    (D.sum U).Values E (fun x => Sum.elim (v x) (w x)) := by
  intro B Δ f t i hi
  have h : ((D.scope t).sum (U.scope t)).Known i := hi
  apply Elt.cases h.isLeft
  · intro C Θ g u he
    choose k hk using he
    let r := t.trans u
    have hh : ((D.scope r).sum (U.scope r)).Known (fun z => i (g z)) := h.scope u
    exact (hv r (hh.left hk)).congr fun z => by simp only [hk z]; rfl
  intro C Θ g u he
  choose k hk using fun z => Book.other (he z)
  let r := t.trans u
  have hh : ((D.scope r).sum (U.scope r)).Known (fun z => i (g z)) := h.scope u
  exact (hw r (hh.right hk)).congr fun z => by simp only [hk z]; rfl

theorem Book.swap_sum (D : Book Γ I) (U : Book Γ J) :
    (D.sum U).Sends (U.sum D) (fun _ => Equiv.sumComm _ _) := by
  intro B Δ f t i hi
  have v := ((Sends.inr U D).join (Sends.inl U D)) t hi
  exact v.congr fun y => by cases i y <;> rfl

end BSV2.RAM.Gen
