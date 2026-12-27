import BSV2.Dirty

namespace BSV2.Sync
open Finset Matrix Function
variable {E X Y Z : Type} [CommRing E] {n m l k c : ℕ}

def Match.connect (f : Y → Option X) (h : ∀ i j t, f i=some t → f j=some t → i=j) : Match (X ⊕ Y) where
  get := Sum.elim (fun _ => none) (fun y => (f y).map Sum.inl)
  free := by
    rintro (i|j) y he
    · cases he
    · obtain ⟨x,_,rfl⟩ := mapped_some.mp he
      rfl
  once := by
    rintro (i|j) (k|r) u h1 h2
    · cases h1
    · cases h1
    · cases h2
    · obtain ⟨x,hx,rfl⟩ := mapped_some.mp h1
      obtain ⟨z,hz,he⟩ := mapped_some.mp h2
      cases he
      exact congrArg Sum.inr (h _ _ _ hx hz)

variable [Fintype X] [DecidableEq X]
theorem partial_permutation (hE : Local E) (f : Y → Option X)
    (h : ∀ i j t, f i=some t → f j=some t → i=j) (w : Y → E) (A : Matrix Y X E)
    (ha : ∀ i j, A i j = if f i = some j then w i else 0) :
    Depth 6 (increment A) := by
  let M := Match.connect f h
  apply (M.weighted_depth hE (Sum.elim (fun _ => 0) w)).congr
  intro x y
  cases y with
  | inl i => simp [M,Match.weighted, Match.connect,increment]
  | inr i =>
    simp only [M,Match.weighted,Match.connect,increment,Sum.elim_inr,Pi.add_apply,
      Function.comp_apply,Matrix.mulVec,dotProduct,ha]
    cases f i <;> simp [ite_mul]

def take (j : Y ↪ X) (w : Y → E) : Matrix Y X E :=
  Matrix.of (fun i t => if j i=t then w i else 0)

theorem take_adder (hE : Local E) (j : Y ↪ X) (w : Y → E) :
    Depth 6 (increment (take j w)) := by
  refine partial_permutation hE (fun i => some (j i)) ?_ w _ ?_
  · intro i k t hi hk
    exact j.injective (Option.some.inj (hi.trans hk.symm))
  · intro i t
    simp [take]

open scoped Classical in
noncomputable def inverseAt (j : X ↪ Y) (y : Y) : Option X :=
  if h : ∃ i, j i = y then some h.choose else none

omit [DecidableEq X] in
theorem inverseAt_iff (j : X ↪ Y) (y : Y) (x : X) : inverseAt j y = some x ↔ j x = y := by
  unfold inverseAt
  split
  next h =>
    have := h.choose_spec
    exact ⟨fun e => Option.some.inj e ▸ this,fun he => congrArg some (j.injective (this.trans he.symm))⟩
  next h => exact iff_of_false (by simp) (fun he => h ⟨_,he⟩)

theorem put_adder [DecidableEq Y] (hE : Local E) (j : X ↪ Y) (w : X → E) :
    Depth 6 (increment (take j w).transpose) := by
  refine partial_permutation hE (inverseAt j) ?_ (fun i => read w (inverseAt j i)) _ ?_
  · intro i k t hi hk
    exact ((inverseAt_iff j i t).mp hi).symm.trans ((inverseAt_iff j k t).mp hk)
  · intro i t
    by_cases he : j t=i
    · rw [(inverseAt_iff _ _ _).mpr he,Matrix.transpose_apply,take,Matrix.of_apply,
        ite_eq_left he,ite_eq_left rfl,read_some]
    · rw [ite_eq_right (mt (inverseAt_iff _ _ _).mp he), Matrix.transpose_apply,take,
        Matrix.of_apply,ite_eq_right he]

theorem diag_adder (hE : Local E) (w : X → E) :
    Depth 6 (increment (Matrix.diagonal w)) := by
  refine partial_permutation hE some ?_ w _ ?_
  · intro i j t hi hj;exact Option.some.inj (hi.trans hj.symm)
  · intro i j;simp [Matrix.diagonal_apply]

theorem circular_adder (A : Phase E m) (hE : Local E) (hl : l=2 ∨ l=3) (hm : m=l^k)
    (f : Fin m → E) :
    Depth (80*k+7) (increment (A.circular f)) := by
  obtain ⟨h1,h2⟩ := axis_depth A hE hl hm
  have hD := diag_adder hE (A.forwardMatrix.mulVec f)
  have h := ((h1.join h1).seq hD).seq (h2.join h2)
  apply (h.mono (by omega)).congr
  intro x w
  cases w with
  | inl i =>
    change A.backwardMatrix.mulVec (A.forwardMatrix.mulVec (x ∘ Sum.inl)) i = x (.inl i)
    rw [Matrix.mulVec_mulVec,A.inverse_product,Matrix.one_mulVec];rfl
  | inr i =>
    change A.backwardMatrix.mulVec (A.forwardMatrix.mulVec (x ∘ Sum.inr) +
      (Matrix.diagonal (A.forwardMatrix.mulVec f)).mulVec
        (A.forwardMatrix.mulVec (x ∘ Sum.inl))) i = _
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,A.inverse_product,Matrix.one_mulVec,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
    rfl

theorem restricted_circular (A : Phase E m) (hE : Local E)
    (hl : l=2 ∨ l=3) (hm : m=l^k) (f : Fin m → E)
    (i j : Fin n ↪ Fin m) (u v : Fin n → E) (cap : n+2*m ≤ c) (h : n ≤ m) :
    Adder (320*k+80) c (take i u * (A.circular f * (take j v).transpose)) := by
  have h1 := (put_adder hE j v).inplace c
  have h2 := (circular_adder A hE hl hm f).inplace c
  have h3 := (take_adder hE i u).inplace c
  have h4 := Adder.compose h1 h2 (by simp only [Fintype.card_fin];omega)
  have h5 := Adder.compose h4 h3 (by simp only [Fintype.card_fin];omega)
  exact h5.mono (by omega) le_rfl

theorem sandwich_entry (A : Matrix (Fin m) (Fin m) E) (i j : Fin n ↪ Fin m)
    (u v : Fin n → E) (x y : Fin n) :
    (take i u * (A * (take j v).transpose)) x y = u x * A (i x) (j y) * v y := by
  simp only [Matrix.mul_apply,take,Matrix.of_apply,Matrix.transpose_apply,ite_mul,zero_mul,
    mul_ite,mul_zero]
  simp [mul_assoc]

end BSV2.Sync

