import BSV2.Combinators

/-! Assemble dependent output circuits in the order of a supplied list. -/
namespace BSV2.Net
variable {R I J : Type} [CommRing R] [DecidableEq J] {A : J → Type}

def collect : List J → (∀ j, Net R I (A j)) → Net R I (Sigma A)
  | [], _ => .finish (fun _ => none)
  | j::l, P =>
    let sel (a : Sigma A) : A j ⊕ Sigma A :=
      if h : a.1=j then .inl (h ▸ a.2) else .inr a
    ((P j).fork (collect l P)).post sel

theorem run_collect (l : List J) (P : ∀ j, Net R I (A j)) (x : I → R)
    {j : J} (hj : j ∈ l) (i : A j) :
    (collect l P).run x ⟨j,i⟩ = (P j).run x i := by
  induction l with
  | nil => cases hj
  | cons a l ih =>
    rw [collect,run_post,Function.comp_apply,run_fork]
    by_cases h : j=a
    · subst j
      simp only [dite_true,Sum.elim_inl]
    · have hj' : j ∈ l := (List.mem_cons.mp hj).resolve_left h
      simp only [h,dite_false,Sum.elim_inr]
      exact ih hj'

omit [CommRing R] in
theorem size_collect (l : List J) (P : ∀ j, Net R I (A j)) :
    (collect l P).size = (l.map (fun j => (P j).size)).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [collect,size_post,size_fork,ih]; rfl

omit [CommRing R] in
theorem size_collect_finset (l : List J) (hl : l.Nodup) (P : ∀ j, Net R I (A j)) :
    (collect l P).size = ∑ j ∈ l.toFinset, (P j).size := by
  rw [size_collect, List.sum_toFinset _ hl]

def collectFin {n : ℕ} {A : Fin n → Type} (P : ∀ j, Net R I (A j)) :
    Net R I (Sigma A) := collect (List.finRange n) P

theorem run_collectFin {n : ℕ} {A : Fin n → Type} (P : ∀ j, Net R I (A j))
    (x : I → R) (j : Fin n) (i : A j) :
    (collectFin P).run x ⟨j,i⟩ = (P j).run x i :=
  run_collect _ P x (by simp) i

omit [CommRing R] in
theorem size_collectFin {n : ℕ} {A : Fin n → Type} (P : ∀ j, Net R I (A j)) :
    (collectFin P).size = ∑ j, (P j).size := by
  rw [collectFin,size_collect_finset _ (List.nodup_finRange n),List.toFinset_finRange]

end BSV2.Net
