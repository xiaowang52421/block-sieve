import BSV2.LunaMovesCanonical

/-! Adjacent checks suffice for the increasing, right-padded code. -/
namespace BSV2.SparseCount
open Finset
variable {G b : ℕ}

def CodeStep (a d : Option (Fin G)) : Prop :=
  ∀ i : Fin G, d = some i → ∃ j : Fin G, a = some j ∧ j < i

instance (a d : Option (Fin G)) : Decidable (CodeStep a d) := by
  unfold CodeStep
  infer_instance

theorem codeStep_trans {a d e : Option (Fin G)}
    (had : CodeStep a d) (hde : CodeStep d e) : CodeStep a e := by
  intro i hi
  obtain ⟨j, hj, hji⟩ := hde i hi
  obtain ⟨k, hk, hkj⟩ := had j hj
  exact ⟨k, hk, hkj.trans hji⟩

def CodeAdjacent (c : Code G b) : Prop :=
  ∀ j : Fin b, if hj : j.val + 1 < b then
    CodeStep (c j) (c ⟨j.val + 1, hj⟩) else True

instance (c : Code G b) : Decidable (CodeAdjacent c) := by
  unfold CodeAdjacent
  infer_instance

theorem codeAdjacent_iff_ordered (c : Code G b) :
    CodeAdjacent c ↔ CodeOrdered c := by
  constructor
  · intro h
    have aux : ∀ n : ℕ, ∀ q : Fin b, q.val = n → ∀ p : Fin b, p < q →
        CodeStep (c p) (c q) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro q hqn p hpq
        by_cases he : p.val + 1 = q.val
        · have hp : p.val + 1 < b := he.trans_lt q.isLt
          have heq : (⟨p.val + 1, hp⟩ : Fin b) = q := Fin.ext he
          have hh : CodeStep (c p) (c ⟨p.val + 1, hp⟩) := by
            simpa only [CodeAdjacent, hp, ↓reduceDIte] using h p
          simpa only [heq] using hh
        · have hlt : p.val + 1 < q.val := by omega
          let r : Fin b := ⟨q.val - 1, by omega⟩
          have hrq : r.val + 1 = q.val := by dsimp [r]; omega
          have hpr : p < r := by change p.val < q.val - 1; omega
          have hrlt : r.val < n := by dsimp [r]; omega
          have hpr' : CodeStep (c p) (c r) := ih r.val hrlt r rfl p hpr
          have hr : r.val + 1 < b := hrq.trans_lt q.isLt
          have heq : (⟨r.val + 1, hr⟩ : Fin b) = q := Fin.ext hrq
          have hrq' : CodeStep (c r) (c q) := by
            have hh : CodeStep (c r) (c ⟨r.val + 1, hr⟩) := by
              simpa only [CodeAdjacent, hr, ↓reduceDIte] using h r
            simpa only [heq] using hh
          exact codeStep_trans hpr' hrq'
    intro p q i hpq hq
    exact aux q.val q rfl p hpq i hq
  · intro h j
    split
    · rename_i hj
      intro i hi
      exact h j ⟨j.val + 1, hj⟩ i (by change j.val < j.val + 1; omega) hi
    · trivial

variable {I : Fin G → Type} [∀ i, DecidableEq (I i)]

theorem mem_choices_adjacent_iff {P : Layer I} {x : Address I} {c : Code G b} :
    c ∈ choices P b x ↔ P.good b x (next P x c) ∧
      (if P.shear then CodeAdjacent c ∧ SelectedChanges P x c else ∀ j, c j = none) := by
  simpa only [codeAdjacent_iff_ordered] using
    (mem_choices_local_iff (P:=P) (x:=x) (c:=c))

variable [∀ i, Fintype (I i)]

theorem successors_sum_local_index {R : Type} [AddCommMonoid R]
    (P : Layer I) (x : Address I) (f : Address I → R) :
    ∑ y ∈ successors P b x, f y =
      ∑ k : Fin ((G + 1)^b),
        if P.good b x (next P x (codeDecode k)) ∧
            (if P.shear then CodeAdjacent (codeDecode k) ∧ SelectedChanges P x (codeDecode k)
             else ∀ j, codeDecode k j = none)
        then f (next P x (codeDecode k)) else 0 := by
  rw [successors_sum_index]
  apply sum_congr rfl
  intro k _
  simp only [mem_choices_adjacent_iff]

end BSV2.SparseCount

