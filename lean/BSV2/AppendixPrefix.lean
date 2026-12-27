import BSV2.AppendixLabels

/-!
Binary first differences. For fixed source and target letters there is
exactly one compatible prefix length. For a given prefix pattern, every
label belongs to at most one source rectangle and one target rectangle.
-/
namespace BSV2.Appendix
open Finset
variable {K : Type} [CommRing K] {t L l a T : ℕ}

def clip (rev : Bool) (x : Letter t) : Option (Fin t) → Letter t
  | none => x
  | some i => fun j => if j < i then x j else if j=i then (if rev then !(x j) else x j) else false

def differing (x y : Letter t) := (univ : Finset (Fin t)).filter fun i => x i ≠ y i

def firstDiff (x y : Letter t) : Option (Fin t) :=
  if h : (differing x y).Nonempty then some ((differing x y).min' h) else none

theorem diff_empty (x y : Letter t) : ¬ (differing x y).Nonempty ↔ x = y := by
  constructor
  · intro h
    exact funext fun i => by
      by_contra hn
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  · rintro rfl
    simp [differing]

theorem firstDiff_none (x y : Letter t) : firstDiff x y = none ↔ x = y := by
  rw [← diff_empty,firstDiff]
  split <;> simp_all

theorem firstDiff_some (x y : Letter t) (i : Fin t) :
    some i = firstDiff x y ↔ x i ≠ y i ∧ ∀ j < i, x j = y j := by
  constructor
  · intro h
    unfold firstDiff at h
    split at h
    · next hne =>
        have hi := Option.some.inj h
        rw [hi]
        refine ⟨(mem_filter.mp (min'_mem _ hne)).2,fun j hj => ?_⟩
        by_contra hne'
        exact hj.not_ge (min'_le _ j (mem_filter.mpr ⟨mem_univ _,hne'⟩))
    · contradiction
  · rintro ⟨hi,hj⟩
    have hmem : i ∈ differing x y := mem_filter.mpr ⟨mem_univ _,hi⟩
    have hne : (differing x y).Nonempty := ⟨i,hmem⟩
    rw [firstDiff,dite_eq_left hne]
    apply congrArg some
    refine le_antisymm ?_ (min'_le _ _ hmem)
    exact le_of_not_gt (fun ht => (mem_filter.mp (min'_mem _ hne)).2 (hj _ ht))

theorem clip_some (x y : Letter t) (i : Fin t) :
    clip false x (some i) = clip true y (some i) ↔ x i ≠ y i ∧ ∀ j < i, x j = y j := by
  constructor
  · intro h
    constructor
    · have hi := congrFun h i
      simp [clip] at hi
      cases hx : x i <;> cases hy : y i <;> simp_all
    · intro j hj
      simpa only [clip,ite_eq_left hj] using congrFun h j
  · rintro ⟨hi,hj⟩
    funext j
    by_cases hlt : j < i
    · simp [clip,hlt,hj j hlt]
    by_cases he : j=i
    · subst j
      cases hx : x i <;> cases hy : y i <;> simp_all [clip]
    · simp [clip,he,hlt]

theorem clip_match (x y : Letter t) (q : Option (Fin t)) :
    clip false x q = clip true y q ↔ q = firstDiff x y := by
  cases q with
  | none => rw [eq_comm (a:=none),firstDiff_none]; rfl
  | some i => rw [clip_some,firstDiff_some]

abbrev Pattern (L t : ℕ) := Fin L → Option (Fin t)
abbrev High (L t : ℕ) := Pattern L t × Label L t

def pattern (v w : Label L t) (i : Fin L) := firstDiff (v i) (w i)
def key (rev : Bool) (q : Pattern L t) (v : Label L t) (i : Fin L) := clip rev (v i) (q i)
def fixedLetters (q : Pattern L t) := (univ : Finset (Fin L)).filter fun i => q i=none

def highMember (l : ℕ) (rev : Bool) (r : High L t) (v : Label L t) :=
  ¬ l ∣ (fixedLetters r.1).card ∧ key rev r.1 v = r.2

instance (l : ℕ) (rev : Bool) (r : High L t) (v : Label L t) :
    Decidable (highMember l rev r v) := by unfold highMember; infer_instance

def highPair (v w : Label L t) : High L t := (pattern v w,key false (pattern v w) v)

theorem key_match (q : Pattern L t) (v w : Label L t) :
    key false q v = key true q w ↔ q = pattern v w := by
  exact ⟨fun h => funext fun i => (clip_match (v i) (w i) (q i)).mp (congrFun h i),
    fun h => funext fun i => (clip_match (v i) (w i) (q i)).mpr (congrFun h i)⟩

theorem pattern_fixed (v w : Label L t) : fixedLetters (pattern v w) = same v w := by
  simp only [fixedLetters,pattern,firstDiff_none,same]

theorem high_unique (l : ℕ) (r : High L t) (v w : Label L t) :
    highMember l false r v ∧ highMember l true r w ↔
      ¬ l ∣ agrees v w ∧ r = highPair v w := by
  constructor
  · rintro ⟨⟨hd,h1⟩,_,h2⟩
    have h3 := (key_match _ _ _).mp (h1.trans h2.symm)
    rw [h3,pattern_fixed] at hd
    exact ⟨hd,Prod.ext h3 (h1.symm.trans (by rw [h3]; rfl))⟩
  · rintro ⟨hd,rfl⟩
    have hkey := (key_match (pattern v w) v w).mpr rfl
    simp only [highMember,highPair,pattern_fixed,hkey,agrees] at *
    exact ⟨⟨hd,trivial⟩,hd,trivial⟩

theorem high_fixed {r : High L t} {v w : Label L t}
    (hv : highMember l false r v) (hw : highMember l true r w) :
    fixedLetters r.1 = same v w := by
  rw [((high_unique l r v w).mp ⟨hv,hw⟩).2]
  exact pattern_fixed v w

def highCost (K : Type) [CommRing K] (T a : ℕ) (r : High L t) : K :=
  -(((fixedLetters r.1).card*T).choose a:K)

theorem high_sum (K : Type) [CommRing K] (T a l : ℕ) (v w : Label L t) :
    (∑ r : High L t, if highMember l false r v ∧ highMember l true r w then
      highCost K T a r else 0) =
      if l ∣ agrees v w then 0 else -((agrees v w*T).choose a:K) := by
  rw [sum_eq_single_of_mem (highPair v w) (mem_univ _)]
  · simp only [high_unique,and_true,highCost,highPair,pattern_fixed,agrees]
    split_ifs <;> simp_all
  · intro r _ hr
    exact ite_eq_right (fun hh => hr ((high_unique l r v w).mp hh).2)

end BSV2.Appendix
