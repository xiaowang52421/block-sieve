import BSV2.AppendixScriptCode

/-!
The stage search uses the fixed ring tables through r and F only. Local
data is used to prove termination; the loop and tests never use choices
of extensions, subspaces, or constants. The bounded version is definitionally
independent of the existence theorem.
-/
namespace BSV2.Appendix.Gen
variable {K : Type} [CommRing K] [Fintype K] [DecidableEq K]
  {q l j p ν b : ℕ} [NeZero l] {F : Phase K l} {r : K ≃ Fin q}

def Valid (F : Phase K l) (j : ℕ) (T : Template K l) :=
  2 ≤ T.width ∧ 1 ≤ T.rows ∧ Saved T.width T.rows T.code.calls j ∧
    Tests F T.code (chars F (Fin T.width))

instance (F : Phase K l) (j : ℕ) (T : Template K l) : Decidable (Valid F j T) := by
  unfold Valid Saved
  infer_instance

def Accept (r : K ≃ Fin q) (F : Phase K l) (j k : ℕ) : Prop :=
  match decodeTemplate l r k with
  | some T => Valid F j T
  | none => False

instance (r : K ≃ Fin q) (F : Phase K l) (j k : ℕ) : Decidable (Accept r F j k) :=
  match h : decodeTemplate l r k with
  | some T => by unfold Accept;rw [h];exact inferInstanceAs (Decidable (Valid F j T))
  | none => by unfold Accept;rw [h];exact isFalse id

def load (r : K ≃ Fin q) (F : Phase K l) (j k : ℕ) (h : Accept r F j k) :
    Template K l :=
  (decodeTemplate l r k).get (by
    unfold Accept at h
    cases e : decodeTemplate l r k with
    | none => rw [e] at h;exact False.elim h
    | some => rfl)

theorem load_eq {k : ℕ} (h : Accept r F j k) :
    decodeTemplate l r k = some (load r F j k h) :=
  (Option.some_get _).symm

theorem load_valid {k : ℕ} (h : Accept r F j k) : Valid F j (load r F j k h) := by
  have he := load_eq h
  have hh := h
  unfold Accept at hh
  rw [he] at hh
  exact hh

theorem accepted [Fact p.Prime] [Fact l.Prime] (r : K ≃ Fin q) (F : Phase K l)
    (B : LocalData K p ν) (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (j : ℕ) :
    ∃ k, Accept r F j k := by
  obtain ⟨A,W,u,hA,hW,hs,P,hp,he⟩ := script_exists F B hl hpl j
  obtain ⟨k,hk⟩ := template_encoded r (⟨A,W,P⟩ : Template K l)
  refine ⟨k,?_⟩
  rw [Accept,hk]
  exact ⟨hA,hW,(Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hp) _).trans hs,
    test_complete he⟩

def first (r : K ≃ Fin q) (F : Phase K l) (j : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k+1 => match first r F j k with
    | some n => some n
    | none => if Accept r F j k then some k else none

theorem first_spec (h : ∃ k, Accept r F j k) (b : ℕ) :
    first r F j b = if Nat.find h < b then some (Nat.find h) else none := by
  induction b with
  | zero => simp [first]
  | succ b ih =>
    rw [first,ih]
    by_cases hb : Nat.find h < b
    · rw [ite_eq_left hb,ite_eq_left (Nat.lt_succ_of_lt hb)]
    by_cases he : Nat.find h = b
    · subst b
      simp [Nat.find_spec h]
    have hn : ¬ Accept r F j b := fun hh => (by omega : b < Nat.find h).not_ge (Nat.find_min' h hh)
    rw [ite_eq_right hb,ite_eq_right (by omega : ¬ Nat.find h < b+1)]
    simp [hn]

def discover (r : K ≃ Fin q) (F : Phase K l) (j b : ℕ) : Option (Template K l) :=
  (first r F j b).bind (decodeTemplate l r)

def winner (r : K ≃ Fin q) (F : Phase K l) (j : ℕ) (h : ∃ k, Accept r F j k) :=
  load r F j (Nat.find h) (Nat.find_spec h)

theorem winner_valid (h : ∃ k, Accept r F j k) : Valid F j (winner r F j h) :=
  load_valid (Nat.find_spec h)

theorem winner_le (h : ∃ k, Accept r F j k) :
    let T := winner r F j h
    T.width ≤ Nat.find h ∧ T.rows ≤ Nat.find h ∧ T.code.size ≤ Nat.find h :=
  decoded_le r (load_eq (Nat.find_spec h))

theorem discover_spec (h : ∃ k, Accept r F j k) (b : ℕ) :
    discover r F j b = if Nat.find h < b then some (winner r F j h) else none := by
  rw [discover,first_spec h]
  split
  · exact load_eq (Nat.find_spec h)
  · rfl

end BSV2.Appendix.Gen
