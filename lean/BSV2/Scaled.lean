import BSV2.Synchronize

/-! Weighted updates on disjoint pairs. -/
namespace BSV2.Sync
variable {E X : Type} [CommRing E]

def Local (E : Type) [CommRing E] := ∀ a : E, IsUnit a ∨ IsUnit (1+a)

def Match.mask (M : Match X) (p : X → Prop) [DecidablePred p] : Match X where
  get i := if p i then M.get i else none
  free i j h := by
    by_cases hi : p i
    · rw [ite_eq_left hi] at h; simp [M.free i j h]
    · simp [hi] at h
  once i j k h g := by
    by_cases hi : p i
    · by_cases hj : p j
      · rw [ite_eq_left hi] at h;rw [ite_eq_left hj] at g
        exact M.once _ _ _ h g
      · simp [hj] at g
    · simp [hi] at h

def Match.weighted (M : Match X) (w : X → E) (x : X → E) (i : X) :=
  x i + w i * read x (M.get i)

def Match.scaler (M : Match X) (w : X → E) (i : X) :=
  if (M.get i).isSome then w i else 1

theorem Match.weighted_unit (M : Match X) (w : X → E) (h : ∀ i, IsUnit (w i)) :
    Depth 3 (M.weighted w) := by
  choose v hv using (fun i => isUnit_iff_exists_inv.mp (h i))
  have ha := ((Depth.scale (M.scaler v)).seq (Depth.shear M)).seq (Depth.scale (M.scaler w))
  refine ha.congr ?_
  intro x i
  simp only [Function.comp_apply,weighted,scaler,act]
  cases he : M.get i with
  | none => simp
  | some j =>
    have h0 := M.free _ _ he
    simp only [Option.isSome_some,ite_true,read_some,h0,Option.isSome_none,
      Bool.false_eq_true,ite_false,one_mul,mul_add,← mul_assoc,hv]

theorem Match.pairwise_update (M : Match X) (w u : X → E) (p : X → Prop) [DecidablePred p] :
    (M.mask p).weighted u ∘ M.weighted w =
      M.weighted (fun i => if p i then w i + u i else w i) := by
  funext x i
  by_cases h : p i
  · cases he : M.get i with
    | none => simp [weighted,mask,he,h]
    | some j =>
      simp [weighted,mask,h,he,M.free _ _ he]
      ring
  · simp [weighted,mask,h]

theorem Match.weighted_depth (M : Match X) (hE : Local E) (w : X → E) :
    Depth 6 (M.weighted w) := by
  classical
  let p (i : X) := ¬IsUnit (w i)
  let v (i : X) := if p i then 1+w i else w i
  have hu (i : X) : IsUnit (v i) := by
    by_cases h : p i
    · rw [show v i=1+w i from ite_eq_left h]
      exact (hE _).resolve_left h
    · rw [show v i=w i from ite_eq_right h]
      exact Classical.byContradiction h
  have h₁ := M.weighted_unit v hu
  have h₂ := (M.mask p).weighted_unit (fun _ => (-1:E)) (fun _ => isUnit_one.neg)
  have he := h₁.seq h₂
  rw [pairwise_update] at he
  have hw : (fun i => if p i then v i + -1 else v i) = w := by
    funext i
    by_cases h : p i <;> simp [v,h]
  rwa [hw] at he

def elementary [DecidableEq X] (i j : X) (a : E) (x : X → E) (r : X) :=
  if r=i then x r + a*x j else x r

def Match.single [DecidableEq X] (i j : X) (h : i≠j) : Match X where
  get k := if k=i then some j else none
  free k v he := by
    split at he
    next =>
      cases he
      rw [ite_eq_right h.symm]
    next => contradiction
  once k v u h₁ h₂ := by
    by_cases hk : k=i
    · by_cases hv : v=i
      · exact hk.trans hv.symm
      · simp [hv] at h₂
    · simp [hk] at h₁

theorem elementary_depth [DecidableEq X] (hE : Local E) {i j : X} (h : i≠j) (a : E) :
    Depth 6 (elementary i j a) := by
  apply ((Match.single i j h).weighted_depth hE (fun _ => a)).congr
  intro x r
  by_cases he : r=i <;> simp [Match.weighted,Match.single,elementary,he]

end BSV2.Sync

