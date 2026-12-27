import BSV2.Synchronize

/-! Convert any disjoint singleton/pair partition into the corresponding
matching. The first element of a pair reads the second element. -/
namespace BSV2.Sync.Match
open Tensor SparseCount
variable {X : Type}

private theorem pair_eq_of (P : Pairing X) {a b : X}
    (hh : (P.split a).1 = (P.split b).1)
    (hd : digit P (P.split a) = digit P (P.split b)) : a = b := by
  apply P.split.injective
  generalize ha : P.split a = u at *
  generalize hb : P.split b = v at *
  rcases u with ⟨i,u⟩
  rcases v with ⟨j,v⟩
  dsimp at hh
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hd)

noncomputable def ofPairMate (P : Pairing X) (y : X) : Option X :=
  if h : digit P (P.split y) = 0 ∧ 1 < 2^(P.dim (P.split y).1) then
    some (P.split.symm ⟨(P.split y).1,⟨1,h.2⟩⟩)
  else none

private theorem mate_info (P : Pairing X) {y x : X} (h : ofPairMate P y = some x) :
    (P.split x).1 = (P.split y).1 ∧ digit P (P.split y) = 0 ∧ digit P (P.split x) = 1 := by
  unfold ofPairMate at h
  split at h
  · rename_i he
    have hx := Option.some.inj h
    subst x
    exact ⟨by rw [Equiv.apply_symm_apply],he.1,by
      unfold digit
      rw [Equiv.apply_symm_apply]⟩
  · cases h

noncomputable def fromPair (P : Pairing X) : Match X where
  get := ofPairMate P
  free i j h := by
    have hj := (mate_info P h).2.2
    cases he : ofPairMate P j with
    | none => rfl
    | some k =>
      have hz := (mate_info P he).2.1
      omega
  once i j k hi hj := by
    have h₁ := mate_info P hi
    have h₂ := mate_info P hj
    exact pair_eq_of P (h₁.1.symm.trans h₂.1) (h₁.2.1.trans h₂.2.1.symm)

private theorem pair_entry_iff (P : Pairing X) (y x : X) :
    pairEntry P y x ↔ y=x ∨ ofPairMate P y=some x := by
  constructor
  · intro h
    by_cases he : y=x
    · exact .inl he
    right
    have hlt : digit P (P.split y) < digit P (P.split x) :=
      lt_of_le_of_ne h.2 (fun hh => he (pair_eq_of P h.1 hh))
    have hb : digit P (P.split x) < 2 :=
      (P.split x).2.isLt.trans_le
        (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (P.dim_le _))
    have hy : digit P (P.split y) = 0 := by omega
    have hx : digit P (P.split x) = 1 := by omega
    have hp : 1 < 2^(P.dim (P.split y).1) := by
      have ht : digit P (P.split x) < 2^(P.dim (P.split x).1) := (P.split x).2.isLt
      rw [hx] at ht
      rw [h.1]
      exact ht
    unfold ofPairMate
    simp only [hy,true_and,hp,dite_true]
    apply congrArg some
    apply pair_eq_of P
    · simpa only [Equiv.apply_symm_apply] using h.1
    · unfold digit
      rw [Equiv.apply_symm_apply]
      exact hx.symm
  · rintro (rfl|h)
    · exact ⟨rfl,le_rfl⟩
    · obtain ⟨hh,hy,hx⟩ := mate_info P h
      exact ⟨hh.symm,by omega⟩

theorem fromPair_act [CommRing E] [Fintype X] [DecidableEq X] (P : Pairing X)
    (v : X → E) : (fromPair P).act v = (pairOp P).mulVec v := by
  funext y
  have hself : ofPairMate P y ≠ some y := by
    intro h
    have hh := mate_info P h
    omega
  have he (x : X) : pairOp (E:=E) P y x =
      (if y=x then 1 else 0) + (if ofPairMate P y=some x then 1 else 0) := by
    rw [pairOp,Matrix.of_apply]
    simp only [pair_entry_iff]
    by_cases h : y=x
    · subst x
      simp [hself]
    · simp [h]
  rw [Matrix.mulVec,dotProduct]
  simp only [he,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  change v y + read v (ofPairMate P y) = _
  cases he' : ofPairMate P y <;> simp [read]

end BSV2.Sync.Match


