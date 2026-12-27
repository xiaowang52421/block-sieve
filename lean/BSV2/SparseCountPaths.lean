import BSV2.SparseCountCodes

/-!
Enumeration of all normal path prefixes. Each proposed code costs a visit,
including proposals rejected by the local test and those in a monomial layer.
-/
namespace BSV2.SparseCount
open Finset
variable {G b H ell h D : ℕ} {I : Fin G → Type}

def ValidPrefix (b : ℕ) : List (Layer I) → Address I → List (Address I) → Prop
  | _, _, [] => True
  | [], _, _::_ => False
  | P::ps, x, y::ys => P.good b x y ∧ ValidPrefix b ps y ys

variable [∀ i, DecidableEq (I i)]

def prefixes (b : ℕ) : List (Layer I) → Address I → Finset (List (Address I))
  | [], _ => {[]}
  | P::ps, x =>
    insert [] ((choices P b x).biUnion fun c =>
      (prefixes b ps (next P x c)).image (List.cons (next P x c)))

theorem mem_prefixes (b : ℕ) (ps : List (Layer I)) (x : Address I) (ys : List (Address I)) :
    ys ∈ prefixes b ps x ↔ ValidPrefix b ps x ys := by
  induction ps generalizing x ys with
  | nil =>
    cases ys <;> simp [prefixes,ValidPrefix]
  | cons P ps ih =>
    cases ys with
    | nil => simp [prefixes,ValidPrefix]
    | cons y ys =>
      rw [prefixes,mem_insert,ValidPrefix]
      constructor
      · rintro (he|hh)
        · contradiction
        obtain ⟨c,hc,h⟩ := mem_biUnion.mp hh
        obtain ⟨zs,hz,he⟩ := mem_image.mp h
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        exact ⟨(mem_choices.mp hc).1,(ih _ _).mp hz⟩
      · rintro ⟨hy,hys⟩
        obtain ⟨c,hc,rfl⟩ := (choice_unique hy).exists
        exact Or.inr (mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨ys,(ih _ _).mpr hys,rfl⟩⟩)

def visits (b : ℕ) : List (Layer I) → Address I → ℕ
  | [], _ => 1
  | P::ps, x => 1 + ∑ c : Code G b,
      if c ∈ choices P b x then visits b ps (next P x c) else 1

theorem prefixes_le_visits (b : ℕ) (ps : List (Layer I)) (x : Address I) :
    (prefixes b ps x).card ≤ visits b ps x := by
  induction ps generalizing x with
  | nil => rw [prefixes,visits,card_singleton]
  | cons P ps ih =>
    rw [prefixes,visits]
    refine (card_insert_le ..).trans ?_
    rw [add_comm _ 1]
    refine Nat.add_le_add_left (card_biUnion_le.trans ?_) _
    calc
      _ ≤ ∑ c ∈ choices P b x, visits b ps (next P x c) :=
        sum_le_sum fun c _ => card_image_le.trans (ih _)
      _ ≤ _ := by
        have hs : ∀ c ∈ choices P b x,
            visits b ps (next P x c) =
              if c ∈ choices P b x then visits b ps (next P x c) else 1 :=
          fun _ hc => (ite_eq_left hc).symm
        exact (sum_congr rfl hs).le.trans (sum_le_sum_of_subset (subset_univ _))

theorem visits_pos (b : ℕ) (ps : List (Layer I)) (x : Address I) : 0 < visits b ps x := by
  cases ps <;> rw [visits] <;> omega

theorem visits_le (b : ℕ) (ps : List (Layer I)) (x : Address I) :
    visits b ps x ≤ (ps.length+1)*((G+1)^b)^ps.length := by
  induction ps generalizing x with
  | nil => simp [visits]
  | cons P ps ih =>
    let M := (G+1)^b
    have hp : 0 < M := by unfold M; positivity
    have hq : 0 < (ps.length+1)*M^ps.length := by positivity
    rw [visits,List.length_cons]
    calc
      _ ≤ 1 + ∑ _c : Code G b, (ps.length+1)*M^ps.length := by
        refine Nat.add_le_add_left (sum_le_sum fun c _ => ?_) _
        split
        · exact ih _
        · exact hq
      _ = 1 + M*((ps.length+1)*M^ps.length) := by
        rw [sum_const,smul_eq_mul,card_univ,code_card]
      _ ≤ M^(ps.length+1) + M*((ps.length+1)*M^ps.length) :=
        Nat.add_le_add_right (Nat.one_le_pow _ _ hp) _
      _ = _ := by change _ = _ * M^(ps.length+1); rw [pow_succ]; ring

def budget (G b D : ℕ) := (D+1)*(G+1)^(D*(b+1))

theorem visits_budget (b : ℕ) (ps : List (Layer I)) (x : Address I) :
    visits b ps x ≤ budget G b ps.length := by
  refine (visits_le b ps x).trans ?_
  rw [budget,← pow_mul]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  rw [mul_comm b]
  exact Nat.mul_le_mul_left _ (by omega)

def allVisits (b : ℕ) (ps : List (Layer I)) (S : Finset (Address I)) :=
  ∑ x ∈ S, visits b ps x

theorem allVisits_le (b : ℕ) (ps : List (Layer I)) (S : Finset (Address I)) :
    allVisits b ps S ≤ S.card * budget G b ps.length := by
  calc
    _ ≤ ∑ _x ∈ S, budget G b ps.length := sum_le_sum fun _ _ => visits_budget .. 
    _ = _ := by rw [sum_const,smul_eq_mul]

end BSV2.SparseCount
