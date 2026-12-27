import BSV2.LunaEdgesForward

/-! The same edge scan with its reads and writes exchanged. -/
namespace BSV2.Row
open SparseCount Coding Finset
variable {R : Type} [CommRing R] {G e β N : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem sum_left_hits {A B C : Type} [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] (x : A) (i : A × B) (f : C → B → R) :
    (∑ r : C, ∑ k : B, if (x,k) = i then f r k else 0) =
      if x = i.1 then ∑ r : C, f r i.2 else 0 := by
  rw [sum_comm]
  exact sum_right_hits x i (fun k r => f r k)

/-- Matrix of the normal branch, with entries outside the selected edges zeroed. -/
def goodMatrix (P : Layer I) (β : ℕ) (M : Op I e R)
    (S : Finset (Address I)) : Op I e R :=
  fun o i => if i.1 ∈ S ∧ P.good β i.1 o.1 then M o i else 0

theorem goodMatrix_mulVec (P : Layer I) (M : Op I e R)
    (S : Finset (Address I)) (v : Cell I e → R) :
    (goodMatrix P β M S).mulVec v = goodPart P β M S v := by
  funext o
  rw [goodPart_address_sum]
  change (∑ i : Cell I e, (if i.1 ∈ S ∧ P.good β i.1 o.1 then M o i else 0) * v i) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S
  · by_cases hg : P.good β x o.1
    · simp [hx,hg]
    · simp [hx,hg]
  · simp [hx]

theorem goodMatrix_transpose_sum (P : Layer I) (M : Op I e R)
    (S : Finset (Address I)) (v : Cell I e → R) (i : Cell I e) :
    (goodMatrix P β M S).transpose.mulVec v i =
      if i.1 ∈ S then
        ∑ y ∈ successors P β i.1, ∑ r : Fin e, M (y,r) i * v (y,r)
      else 0 := by
  change (∑ o : Cell I e,
    (if i.1 ∈ S ∧ P.good β i.1 o.1 then M o i else 0) * v o) = _
  rw [Fintype.sum_prod_type]
  by_cases hi : i.1 ∈ S
  · rw [ite_eq_left hi]
    unfold successors
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy : P.good β i.1 y <;> simp [hi,hy]
  · rw [ite_eq_right hi]
    simp [hi]

/-- Traverse the same canonical edges as edgeForward, reading the destination
and accumulating at the source. -/
def edgeReverse (E : Address I ≃ Fin N) (P : Layer I) (β : ℕ)
    (M : Op I e R) (S : Finset (Address I)) (v : Cell I e → R)
    (i : Cell I e) : R :=
  ∑ a : Fin N, if E.symm a ∈ S then
    ∑ d : Fin ((G+1)^β), if codeDecode d ∈ choices P β (E.symm a) then
      ∑ r : Fin e, ∑ k : Fin e,
        if (E.symm a,k) = i then
          M (next P (E.symm a) (codeDecode d),r) (E.symm a,k) *
            v (next P (E.symm a) (codeDecode d),r)
        else 0
      else 0
    else 0

theorem edgeReverse_eq (E : Address I ≃ Fin N) (P : Layer I)
    (M : Op I e R) (S : Finset (Address I)) (v : Cell I e → R) :
    edgeReverse E P β M S v = (goodMatrix P β M S).transpose.mulVec v := by
  funext i
  unfold edgeReverse
  simp_rw [sum_left_hits]
  have hs (x : Address I) :
      (∑ d : Fin ((G+1)^β), if codeDecode d ∈ choices P β x then
        if x = i.1 then ∑ r : Fin e,
          M (next P x (codeDecode d),r) (x,i.2) * v (next P x (codeDecode d),r)
        else 0 else 0) =
      if x = i.1 then
        ∑ y ∈ successors P β x, ∑ r : Fin e, M (y,r) i * v (y,r)
      else 0 := by
    by_cases hx : x = i.1
    · simp only [hx, ite_true]
      exact (successors_sum_index P i.1 β
        (fun y => ∑ r : Fin e, M (y,r) i * v (y,r))).symm
    · simp only [hx,ite_false,ite_self,sum_const_zero]
  have ha (x : Address I) :
      (if x ∈ S then
        if x = i.1 then ∑ y ∈ successors P β x, ∑ r : Fin e, M (y,r) i * v (y,r)
        else 0 else 0) =
      if x = i.1 then
        if i.1 ∈ S then
          ∑ y ∈ successors P β i.1, ∑ r : Fin e, M (y,r) i * v (y,r)
        else 0 else 0 := by
    by_cases hx : x = i.1
    · subst x
      simp
    · simp [hx]
  calc
    _ = ∑ a : Fin N, if E.symm a ∈ S then
          if E.symm a = i.1 then
            ∑ y ∈ successors P β (E.symm a), ∑ r : Fin e, M (y,r) i * v (y,r)
          else 0 else 0 :=
      sum_congr rfl (fun a _ =>
        congrArg (fun z : R => if E.symm a ∈ S then z else 0) (hs (E.symm a)))
    _ = ∑ a : Fin N, if E.symm a = i.1 then
          if i.1 ∈ S then
            ∑ y ∈ successors P β i.1, ∑ r : Fin e, M (y,r) i * v (y,r)
          else 0 else 0 :=
      sum_congr rfl (fun a _ => ha (E.symm a))
    _ = ∑ x : Address I, if x = i.1 then
          if i.1 ∈ S then
            ∑ y ∈ successors P β i.1, ∑ r : Fin e, M (y,r) i * v (y,r)
          else 0 else 0 :=
      E.symm.sum_comp (fun x : Address I => if x = i.1 then
        if i.1 ∈ S then
          ∑ y ∈ successors P β i.1, ∑ r : Fin e, M (y,r) i * v (y,r)
        else 0 else 0)
    _ = _ := by
      simpa using (goodMatrix_transpose_sum P M S v i).symm

/-- The two scans are adjoint under the finite coordinate pairing. -/
theorem edgeForward_reverse_pair (E : Address I ≃ Fin N) (P : Layer I)
    (M : Op I e R) (S : Finset (Address I)) (u v : Cell I e → R) :
    (∑ o : Cell I e, edgeForward E P β M S u o * v o) =
      ∑ i : Cell I e, u i * edgeReverse E P β M S v i := by
  rw [edgeForward_eq, ← goodMatrix_mulVec, edgeReverse_eq]
  change (∑ o : Cell I e, (∑ i : Cell I e, goodMatrix P β M S o i * u i) * v o) =
    ∑ i : Cell I e, u i * (∑ o : Cell I e, goodMatrix P β M S o i * v o)
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro o _
  ring

end BSV2.Row






