import BSV2.Requested

/-! The direct paths are compiled only on reachable normal edges. -/
namespace BSV2.Row
open SparseCount Coding Finset
variable {R : Type} [CommRing R] {G e β : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def advance (P : Layer I) (β : ℕ) (S : Finset (Address I)) :=
  S.biUnion (successors P β)

def edges (P : Layer I) (β : ℕ) (S : Finset (Address I)) :=
  ∑ x ∈ S, (successors P β x).card

def ticks (ps : List (Layer I)) (β : ℕ) (S : Finset (Address I)) :=
  ∑ x ∈ S, (visits β ps x - 1)

omit [∀ i, Fintype (I i)] in
theorem ticks_le (ps : List (Layer I)) (β : ℕ) (S : Finset (Address I)) :
    ticks ps β S ≤ allVisits β ps S :=
  sum_le_sum (fun _ _ => Nat.sub_le ..)

theorem visit_union {X Y : Type} [DecidableEq Y] (T : Finset X)
    (A : X → Finset Y) (f : Y → ℕ) :
    ∑ y ∈ T.biUnion A, f y ≤ ∑ x ∈ T, ∑ y ∈ A x, f y := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [biUnion_insert,sum_insert hx]
    have he := sum_union_inter (s₁:=A x) (s₂:=T.biUnion A) (f:=f)
    omega

theorem tick_step (P : Layer I) (ps : List (Layer I)) (β : ℕ) (S : Finset (Address I)) :
    edges P β S + ticks ps β (advance P β S) ≤ ticks (P::ps) β S := by
  unfold edges ticks advance
  apply (Nat.add_le_add_left (visit_union S (successors P β)
    (fun y => visits β ps y - 1)) _).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have he : (successors P β x).card +
      (∑ y ∈ successors P β x, (visits β ps y - 1)) =
      ∑ y ∈ successors P β x, visits β ps y := by
    rw [card_eq_sum_ones,← sum_add_distrib]
    exact sum_congr rfl (fun y _ => by have := visits_pos β ps y;omega)
  rw [he,successors_sum,visits,Nat.add_sub_cancel_left]
  calc
    _ = ∑ c ∈ choices P β x, if c ∈ choices P β x then visits β ps (next P x c) else 1 :=
      sum_congr rfl (fun c hc => (ite_eq_left hc).symm)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def sources (P : Layer I) (β : ℕ) (S : Finset (Address I)) (y : Address I) :=
  S.filter fun x => P.good β x y

theorem source_count (P : Layer I) (β : ℕ) (S : Finset (Address I)) :
    ∑ y, (sources P β S y).card = edges P β S := by
  simp only [sources,card_filter,edges,successors]
  rw [sum_comm]

theorem source_cost (P : Layer I) (β e : ℕ) (S : Finset (Address I)) :
    ∑ o : Cell I e, (strip e (sources P β S o.1)).card = edges P β S * e^2 := by
  rw [Fintype.sum_prod_type]
  simp only [strip_size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,← sum_mul]
  rw [source_count]
  ring

abbrev Op (I : Fin G → Type) (e : ℕ) (R : Type) := Matrix (Cell I e) (Cell I e) R

def Supported (P : Layer I) (M : Op I e R) : Prop :=
  ∀ i j, M j i ≠ 0 → P.link i.1 j.1

def goodPart (P : Layer I) (β : ℕ) (M : Op I e R) (S : Finset (Address I))
    (x : Cell I e → R) (o : Cell I e) :=
  ∑ i ∈ strip e (sources P β S o.1), M o i * x i

theorem good_cost (P : Layer I) (β : ℕ) (M : Op I e R) (S : Finset (Address I)) :
    Feasible (goodPart P β M S) (edges P β S * e^2) := by
  rw [← source_cost P β e S]
  exact Feasible.sparse_rows (fun o : Cell I e => strip e (sources P β S o.1))
    (fun o i => M o i) (fun _ i => some i)

theorem good_supported (P : Layer I) (β : ℕ) (M : Op I e R) (S : Finset (Address I))
    (x : Cell I e → R) :
    pick (strip e (advance P β S)) (goodPart P β M S x) = goodPart P β M S x := by
  funext o
  by_cases h : o.1 ∈ advance P β S
  · rw [pick,ite_eq_left (strip_mem.mpr h)]
  · rw [pick,ite_eq_right (mt strip_mem.mp h)]
    symm
    unfold goodPart
    apply sum_eq_zero
    intro i hi
    obtain ⟨hs,hg⟩ := mem_filter.mp (strip_mem.mp hi)
    exact False.elim (h (mem_biUnion.mpr ⟨_,hs,mem_filter.mpr ⟨mem_univ _,hg⟩⟩))

theorem good_eq {P : Layer I} {M : Op I e R} (hs : Supported P M)
    (β : ℕ) (S : Finset (Address I)) (x : Cell I e → R) :
    let T := strip e (abnormal P β)
    goodPart P β M S x = pick Tᶜ (M.mulVec (pick Tᶜ (pick (strip e S) x))) := by
  dsimp only
  funext o
  have norm (j : Cell I e) : j ∈ (strip e (abnormal P β))ᶜ ↔ P.normal β j.1 := by
    simp [strip_mem,abnormal]
  by_cases ho : P.normal β o.1
  · rw [pick,ite_eq_left ((norm o).mpr ho)]
    unfold goodPart Matrix.mulVec dotProduct
    refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
    · intro i hi
      dsimp only
      by_cases hm : M o i=0
      · rw [hm, zero_mul]
      by_cases hS : i.1 ∈ S
      · have hn : ¬ P.normal β i.1 := fun hi' =>
          (mem_sdiff.mp hi).2 (strip_mem.mpr (mem_filter.mpr ⟨hS,hi',hs i o hm,ho⟩))
        rw [pick,ite_eq_right (mt (norm i).mp hn),mul_zero]
      · simp [pick,strip_mem,hS]
    · intro i hi
      obtain ⟨hi',hg⟩ := mem_filter.mp (strip_mem.mp hi)
      rw [pick,ite_eq_left ((norm i).mpr hg.1),pick,ite_eq_left (strip_mem.mpr hi')]
  · rw [pick,ite_eq_right (mt (norm o).mp ho)]
    unfold goodPart
    exact sum_eq_zero fun i hi => (ho (mem_filter.mp (strip_mem.mp hi)).2.2.2).elim

end BSV2.Row

