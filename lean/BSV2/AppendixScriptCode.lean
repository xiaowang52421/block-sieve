import BSV2.AppendixInstructionCode

/-!
Every natural number represents at most one script. Header fields are
decoded by unpairing; each is at most the original number. The body is a
mixed-radix expansion. Unused codes fail the validation predicate.
-/
namespace BSV2.Appendix.Gen
variable {K X I O : Type} [CommRing K] [Fintype X] [DecidableEq K] [DecidableEq X]
  {l q i o : ℕ} [NeZero l]

def tapeCount (q v l o : ℕ) : ℕ → ℕ → ℕ
  | 0, i => (i+1)^o
  | a+1, i => instrCount q v l i * tapeCount q v l o a (i+1)

def tapeWidth (q v l i o n : ℕ) := tapeCount q v l o n i

def parseScript (l : ℕ) [NeZero l] (r : K ≃ Fin q) (x : X ≃ Fin (Fintype.card X))
    (e : O ≃ Fin o) (n : ℕ) {I : Type} {i : ℕ} (s : I ≃ Fin i) :
    Fin (tapeWidth q (Fintype.card X) l i o n) → Option (Script K X l I O) :=
  match n with
  | 0 => fun k => some (.done ((funCode e (optCode s)).symm k))
  | n+1 => fun k =>
    let v := finProdFinEquiv.symm k
    match parseGate l r x s v.1 with
    | none => none
    | some g => (parseScript l r x e n (optCode s) v.2).map (Script.put g)

theorem parse_size (r : K ≃ Fin q) (x : X ≃ Fin (Fintype.card X))
    (e : O ≃ Fin o) (n : ℕ) (s : I ≃ Fin i)
    (k : Fin (tapeWidth q (Fintype.card X) l i o n)) (P : Script K X l I O)
    (h : parseScript l r x e n s k = some P) : P.size = n := by
  induction n generalizing I i with
  | zero =>
    rw [parseScript] at h
    cases h
    rfl
  | succ n ih =>
    rw [parseScript] at h
    dsimp only at h
    split at h
    · contradiction
    · obtain ⟨Q,hq,hp⟩ := Option.map_eq_some_iff.mp h
      subst P
      rw [Script.size,ih _ _ _ hq]

theorem script_encoded (r : K ≃ Fin q) (x : X ≃ Fin (Fintype.card X)) (e : O ≃ Fin o)
    (P : Script K X l I O) (s : I ≃ Fin i) :
    ∃ k, parseScript l r x e P.size s k = some P := by
  induction P generalizing i o with
  | done z =>
    refine ⟨funCode e (optCode s) z,?_⟩
    change parseScript l r x e 0 s (funCode e (optCode s) z) = _
    exact congrArg (fun y => some (Script.done (K:=K) (X:=X) (l:=l) y))
      ((funCode e (optCode s)).symm_apply_apply z)
  | put g P ih =>
    obtain ⟨a,ha⟩ := gate_encoded r x s g
    obtain ⟨b,hb⟩ := ih e (optCode s)
    refine ⟨finProdFinEquiv (a,b),?_⟩
    simp only [Script.size,parseScript,Equiv.symm_apply_apply,ha,hb,Option.map_some]

def alphabet (l A : ℕ) [NeZero l] : Plane l A ≃ Fin (Fintype.card (Plane l A)) :=
  (planeOrder l A).trans (finCongr (plane_card l A).symm)

structure Template (K : Type) [CommRing K] (l : ℕ) [NeZero l] where
  width : ℕ
  rows : ℕ
  code : Script K (Plane l width) l (Fin rows) (Fin rows)

def fields (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let a := k.unpair
  let w := a.2.unpair
  (a.1,w.1,w.2.unpair)

def decodeTemplate (l : ℕ) [NeZero l] (r : K ≃ Fin q) (k : ℕ) : Option (Template K l) :=
  let (A,W,n,z) := fields k
  if h : z < tapeWidth q (Fintype.card (Plane l A)) l W W n then
    (parseScript l r (alphabet l A) (Equiv.refl _) n (Equiv.refl _) ⟨z,h⟩).map
      (fun P => ⟨A,W,P⟩)
  else none

theorem template_encoded (r : K ≃ Fin q) (T : Template K l) :
    ∃ k, decodeTemplate l r k = some T := by
  obtain ⟨A,W,P⟩ := T
  obtain ⟨z,he⟩ := script_encoded r (alphabet l A) (Equiv.refl _) P (Equiv.refl _)
  refine ⟨Nat.pair A (Nat.pair W (Nat.pair P.size z.val)),?_⟩
  have hf : fields (Nat.pair A (Nat.pair W (Nat.pair P.size z.val))) = (A,W,P.size,z.val) := by
    simp only [fields,Nat.unpair_pair]
  unfold decodeTemplate
  rw [hf]
  dsimp only
  rw [dite_eq_left z.isLt,he]
  rfl

theorem header_le (k : ℕ) :
    (fields k).1 ≤ k ∧ (fields k).2.1 ≤ k ∧ (fields k).2.2.1 ≤ k ∧ (fields k).2.2.2 ≤ k := by
  have h : k.unpair.2 ≤ k := Nat.unpair_right_le _
  have h' := (Nat.unpair_right_le _).trans h
  exact ⟨Nat.unpair_left_le _,(Nat.unpair_left_le _).trans h,
    (Nat.unpair_left_le _).trans h',(Nat.unpair_right_le _).trans h'⟩

theorem decoded_le (r : K ≃ Fin q) {k : ℕ} {T : Template K l}
    (h : decodeTemplate l r k = some T) :
    T.width ≤ k ∧ T.rows ≤ k ∧ T.code.size ≤ k := by
  have hk := header_le k
  unfold decodeTemplate at h
  dsimp only at h
  split at h
  · obtain ⟨P,hp,hT⟩ := Option.map_eq_some_iff.mp h
    subst T
    exact ⟨hk.1,hk.2.1,(parse_size _ _ _ _ _ _ P hp).le.trans hk.2.2.1⟩
  · contradiction

end BSV2.Appendix.Gen
