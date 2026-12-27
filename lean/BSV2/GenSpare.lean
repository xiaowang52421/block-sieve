import BSV2.GenSelectIndex

/-! Compute the unused labels of an injection, in key order.
The same operation provides both a disjoint workspace and a relabelling
of the original set extended by the untouched positions. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}

namespace Book
open Function
variable {D : Book Γ I} {U : Book Γ J} {V : Book Γ K} {r : ∀ x, I x ↪ J x}

theorem Sends.extend (h : D.Sends U (fun x => r x)) :
    ∃ (L : A → Type) (W : Book Γ L) (e : ∀ x, I x ⊕ L x ≃ J x),
      (D.sum W).Sends U (fun x => e x) ∧ (∀ x i, e x (.inl i) = r x i) ∧
      ∀ x, D.size x+W.size x = U.size x := by
  classical
  let : ∀ x, Fintype (I x) := fun x => Fintype.ofEquiv _ (D.key x).symm
  let : ∀ x, Fintype (J x) := fun x => Fintype.ofEquiv _ (U.key x).symm
  let S (x : A) := Finset.univ.filter (fun j : J x => ¬∃ i, r x i=j)
  have spec (x) (j) : j ∈ S x ↔ ¬∃ i, r x i=j := by simp [S]
  have c : U.Chosen S := by
    intro B Δ f t i hi
    apply ((h.scope t).preimage (r:=fun y => r (f y)) hi).blank.congr
    intro y
    rw [spec]
    constructor
    · rintro e ⟨a,ha⟩
      have hs := (Sync.inverseAt_iff _ _ _).mpr ha
      rw [e] at hs
      cases hs
    intro hn
    cases e : Sync.inverseAt (r (f y)) (i y) with
    | none => rfl
    | some a => exact (hn ⟨_,(Sync.inverseAt_iff ..).mp e⟩).elim
  let W := c.book
  let p x : I x ⊕ ↥(S x) → J x := Sum.elim (r x) Subtype.val
  have he x : Bijective (p x) := by
    constructor
    · rintro (a|a) (b|b) e
      · exact congrArg Sum.inl ((r x).injective e)
      · exact ((spec _ _).mp b.property ⟨a,e⟩).elim
      · exact ((spec _ _).mp a.property ⟨b,e.symm⟩).elim
      exact congrArg Sum.inr (Subtype.ext e)
    intro j
    by_cases hj : ∃ i, r x i=j
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨.inl i,rfl⟩
    exact ⟨.inr ⟨j,(spec x j).mpr hj⟩,rfl⟩
  let e x := Equiv.ofBijective (p x) (he x)
  refine ⟨_,W,e,h.join c.includeVal,fun _ _ => rfl,fun x => ?_⟩
  exact ((D.sum W).card x).symm.trans ((Fintype.card_congr (e x)).trans (U.card x))

theorem Sends.spare (h : D.Sends U (fun x => r x)) (V : Book Γ K)
    (hu : ∀ x, D.size x+V.size x≤U.size x) :
    ∃ j : ∀ x, K x ↪ J x, V.Sends U (fun x => j x) ∧ ∀ x i k, r x i≠j x k := by
  obtain ⟨L,W,e,hs,he,hl⟩ := h.extend (r:=r)
  have le (x) : V.size x ≤ W.size x := by have := hu x; have := hl x; omega
  let i (x : A) : K x ↪ L x := ((V.key x).toEmbedding.trans
    (Fin.castLEEmb (le x))).trans (W.key x).symm.toEmbedding
  have hi : V.Sends W (fun x => i x) := by
    intro B Δ f t a ha
    apply ha.calc.congr
    intro y
    exact (congrArg Fin.val ((W.key (f y)).apply_symm_apply
      (Fin.castLE (le (f y)) (V.key _ (a y))))).symm
  refine ⟨fun x => ((i x).trans Embedding.inr).trans (e x).toEmbedding,
    (hi.comp (Sends.inr D W)).comp hs,?_⟩
  intro x a k hk
  have hv := (e x).injective ((he x a).trans hk)
  cases hv

end Book

end BSV2.RAM.Gen
