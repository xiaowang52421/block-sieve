import BSV2.AppendixSearchExecution

/-! A fixed list of all components of the fixed modulus. The RAM code
consults this list at compilation, with no component oracle at runtime. -/
namespace BSV2.Appendix.Gen
open RAM RAM.Expr Finset
variable {b j v B : ℕ} {A : Machines b}

structure Suite (A : Machines b) where
  test : ∀ q, Verifier (A q)
  parts : List (Part b)
  complete : ∀ q, q ∈ parts

namespace Suite
variable (D : Suite A)

def registry : Registry A := ⟨fun q => (D.test q).audit⟩

def largest := max (max 4 (b^6)) (univ.sup fun q => (D.test q).trial.largest)

theorem test_le (q : Part b) : (D.test q).trial.largest ≤ D.largest :=
  (le_sup (f:=fun q => (D.test q).trial.largest) (mem_univ q)).trans (le_max_right _ _)

def group (credit stage : ℕ) : List (Part b) → Expr
  | [] => .lit 1
  | q::qs => .branch (.op .lt ((D.test q).search credit stage) (.reg credit))
      (group credit stage qs) (.lit 0)

def groupTime (v : ℕ) : List (Part b) → ℕ
  | [] => 1
  | q::qs => (D.test q).searchTime v + groupTime v qs + 4

theorem group_polynomial (qs : List (Part b)) : PolynomialTime (fun v => D.groupTime v qs) := by
  induction qs with
  | nil => exact PolynomialTime.constant 1
  | cons q _ ih => exact ((D.test q).search_polynomial.add ih).add (.constant 4)

def eligible (j v : ℕ) : List (Part b) → Prop
  | [] => True
  | q::qs => (D.test q).cap j ≤ v ∧ eligible j v qs

instance instDecidableEligible (j v : ℕ) (qs : List (Part b)) : Decidable (D.eligible j v qs) :=
  match qs with
  | [] => isTrue trivial
  | q::qs => @instDecidableAnd _ _ (inferInstanceAs (Decidable ((D.test q).cap j ≤ v)))
      (instDecidableEligible j v qs)

theorem eligible_iff (qs : List (Part b)) :
    D.eligible j v qs ↔ ∀ q ∈ qs, D.registry.need q j ≤ v := by
  induction qs with
  | nil => simp [eligible]
  | cons q qs ih =>
    simp only [eligible,ih,List.forall_mem_cons]
    rfl

variable {m s : Mem} {credit stage : ℕ}

theorem group_ok (hc : s credit=v) (hj : s stage=j) (hr : room v ≤ B)
    (hl : D.largest ≤ B) (h1 : j ≤ v) (qs : List (Part b)) :
    Runs m s B (D.groupTime v qs) (if D.eligible j v qs then 1 else 0)
      (D.group credit stage qs) := by
  have hv := room_one hr
  induction qs with
  | nil =>
    rw [ite_eq_left (show D.eligible j v [] from trivial)]
    exact lit_ok _ _ (by omega)
  | cons q qs ih =>
    let C := D.test q
    have hw := C.search_ok (m:=m) hc hj hr ((D.test_le q).trans hl) h1
    have ht := lt_ok hw (slot_ok m credit hc (show v ≤ B by omega)) (by omega)
    rw [group,groupTime]
    by_cases hq : C.cap j ≤ v
    · rw [ite_eq_left hq,ite_eq_left (C.stop_ready hq).2.1] at ht
      have he : D.eligible j v (q::qs) ↔ D.eligible j v qs := and_iff_right hq
      simp only [he]
      exact (yes_ok ht (by decide) ih _).mono (by unfold C;omega)
    · rw [ite_eq_right hq,ite_eq_right (lt_irrefl _)] at ht
      rw [ite_eq_right (show ¬ D.eligible j v (q::qs) from fun h => hq h.1)]
      exact (no_ok ht _ (lit_ok _ _ (Nat.zero_le _))).mono (by unfold C;omega)

end Suite
end BSV2.Appendix.Gen
