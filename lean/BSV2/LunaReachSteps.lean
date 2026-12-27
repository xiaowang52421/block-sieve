import BSV2.LunaReach

/-! Relate the recursively defined reachable sets to executing a list prefix. -/
namespace BSV2.Row
open SparseCount
variable {G : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem prefixReach_eq_foldl_take (ps : List (Layer I)) (β : ℕ)
    (S : Finset (Address I)) (j : ℕ) :
    prefixReach ps β S j = (ps.take j).foldl (fun T P => advance P β T) S := by
  induction ps generalizing S j with
  | nil => cases j <;> rfl
  | cons P ps ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (advance P β S) j

theorem prefixReach_succ (ps : List (Layer I)) (β : ℕ)
    (S : Finset (Address I)) (j : ℕ) (hj : j < ps.length) :
    prefixReach ps β S (j+1) = advance ps[j] β (prefixReach ps β S j) := by
  induction ps generalizing S j with
  | nil => simp at hj
  | cons P ps ih =>
    cases j with
    | zero => simp [prefixReach]
    | succ j =>
      have hj' : j < ps.length := by simpa using hj
      simpa only [prefixReach, List.getElem_cons_succ] using ih (advance P β S) j hj'

end BSV2.Row
