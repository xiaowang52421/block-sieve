import BSV2.LunaEdgesIndex

/-! Forward scatter enumeration and its equality with the normal branch. -/
namespace BSV2.Row
open SparseCount Coding Finset
variable {R : Type} [CommRing R] {G e β N : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem sum_right_hits {A B C : Type} [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] (y : A) (o : A × B) (f : B → C → R) :
    (∑ r : B, ∑ k : C, if (y,r) = o then f r k else 0) =
      if y = o.1 then ∑ k : C, f o.2 k else 0 := by
  rcases o with ⟨z,s⟩
  by_cases h : y = z
  · subst z
    rw [sum_comm]
    simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq,h]

theorem goodPart_address_sum (P : Layer I) (M : Op I e R)
    (S : Finset (Address I)) (v : Cell I e → R) (o : Cell I e) :
    goodPart P β M S v o =
      ∑ x : Address I, if x ∈ S then
        if P.good β x o.1 then ∑ k : Fin e, M o (x,k) * v (x,k) else 0
        else 0 := by
  unfold goodPart strip sources
  rw [sum_product,sum_filter]
  conv_rhs => rw [← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]

/-- The outer address scan and inner numerical code scan scatter to the destination.
The two coordinate loops add the corresponding matrix entry times the input. -/
def edgeForward (E : Address I ≃ Fin N) (P : Layer I) (β : ℕ)
    (M : Op I e R) (S : Finset (Address I)) (v : Cell I e → R)
    (o : Cell I e) : R :=
  ∑ a : Fin N, if E.symm a ∈ S then
    ∑ d : Fin ((G+1)^β), if codeDecode d ∈ choices P β (E.symm a) then
      ∑ r : Fin e, ∑ k : Fin e,
        if (next P (E.symm a) (codeDecode d),r) = o then
          M (next P (E.symm a) (codeDecode d),r) (E.symm a,k) * v (E.symm a,k)
        else 0
      else 0
    else 0

theorem edgeForward_eq (E : Address I ≃ Fin N) (P : Layer I)
    (M : Op I e R) (S : Finset (Address I)) (v : Cell I e → R) :
    edgeForward E P β M S v = goodPart P β M S v := by
  funext o
  unfold edgeForward
  simp_rw [sum_right_hits]
  have hs (x : Address I) :
      (∑ d : Fin ((G+1)^β), if codeDecode d ∈ choices P β x then
        if next P x (codeDecode d) = o.1 then
          ∑ k : Fin e, M (next P x (codeDecode d),o.2) (x,k) * v (x,k)
        else 0 else 0) =
      if P.good β x o.1 then ∑ k : Fin e, M (o.1,o.2) (x,k) * v (x,k) else 0 :=
    sum_code_hit P β x o.1
      (fun y => ∑ k : Fin e, M (y,o.2) (x,k) * v (x,k))
  simp_rw [hs]
  exact (E.symm.sum_comp (fun x : Address I =>
    if x ∈ S then if P.good β x o.1 then
      ∑ k : Fin e, M (o.1,o.2) (x,k) * v (x,k) else 0 else 0)).trans
    (goodPart_address_sum P M S v o).symm

end BSV2.Row



