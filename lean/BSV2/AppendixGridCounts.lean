import BSV2.AppendixGridRaw

/-!
The selected-cell count, retained-root count and cumulative volume
advance in one original-address ordering. Only a selected origin
increments the last two counters.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]

namespace Layout
variable (D : Layout I) (x : Address I)

omit [∀ i, DecidableEq (I i)] in
theorem origin_tag (z : Tags D.pairs) : (cubes D.pairs (D.originAt z)).1 = z :=
  congrArg Sigma.fst ((cubes D.pairs).apply_symm_apply ⟨z,origin D.pairs z⟩)

theorem miss (hx : x ∉ D.selected ∨ D.siteKey x ≠ Query.root.value D x) :
    ∀ z ∈ D.tags, D.tagKey z ≠ D.siteKey x := by
  intro z hz he
  have hu : D.originAt z = x := D.siteInj he
  apply hx.elim
  · exact fun h => h (hu ▸ ((keep_iff z).mp hz : D.originAt z ∈ D.selected))
  · intro h
    apply h
    rw [Query.root_key,← hu,D.origin_tag]
    rfl

omit [∀ i, DecidableEq (I i)] in
theorem site_next (hx : x ∈ D.selected) :
    D.siteCount (D.siteKey x+1) = D.siteCount (D.siteKey x)+1 :=
  Prefix.unit_step D.siteInj hx

omit [∀ i, DecidableEq (I i)] in
theorem site_miss (hx : x ∉ D.selected) :
    D.siteCount (D.siteKey x+1) = D.siteCount (D.siteKey x) :=
  Prefix.skip fun _ h he => hx ((D.siteInj he) ▸ h)

theorem tag_next (hx : x ∈ D.selected) (he : D.siteKey x = Query.root.value D x) :
    D.tagCount (D.siteKey x+1) = D.tagCount (D.siteKey x)+1 := by
  rw [he,Query.root_key]
  exact Prefix.unit_step D.tagInj (D.tag_of_site x hx)

theorem volume_next (hx : x ∈ D.selected) (he : D.siteKey x = Query.root.value D x) :
    D.volume (D.siteKey x+1) = D.volume (D.siteKey x) + 2^(Query.width.value D x) := by
  rw [he,Query.root_key,Query.width_eq]
  exact Prefix.step D.tagInj (D.tag_of_site x hx) D.scale

end Layout

inductive Counter where
  | sites | tags | volume

namespace Counter
variable (p : Counter) (D : Layout I) (x : Address I)

def value (i : ℕ) :=
  match p with
  | sites => D.siteCount i
  | tags => D.tagCount i
  | volume => D.volume i

def contribution :=
  match p with
  | sites => 1
  | tags => if D.siteKey x = Query.root.value D x then 1 else 0
  | volume => if D.siteKey x = Query.root.value D x then 2^(Query.width.value D x) else 0

def increment := if x ∈ D.selected then p.contribution D x else 0

theorem bound (i : ℕ) : p.value D i ≤ total I := by
  obtain ⟨h₁,h₂,h₃⟩ := D.count_bounds i
  cases p with
  | sites => exact h₁.trans D.size_le
  | tags => exact h₂.trans (D.blocks_le.trans D.size_le)
  | volume => exact h₃.trans D.size_le

theorem start : p.value D 0 = 0 := by
  cases p with
  | sites => exact Prefix.begin_count _ _
  | tags => exact Prefix.begin_count _ _
  | volume => exact Prefix.begin_mass _ _ _

theorem next :
    p.value D (D.siteKey x+1) = p.value D (D.siteKey x) + p.increment D x := by
  by_cases hx : x ∈ D.selected
  · rw [increment,ite_eq_left hx]
    by_cases he : D.siteKey x = Query.root.value D x
    · cases p with
      | sites => exact D.site_next x hx
      | tags => simpa only [value,contribution,he,ite_true] using D.tag_next x hx he
      | volume => simpa only [value,contribution,he,ite_true] using D.volume_next x hx he
    · have hm := D.miss x (Or.inr he)
      cases p with
      | sites => exact D.site_next x hx
      | tags =>
        rw [contribution,ite_eq_right he,Nat.add_zero]
        exact Prefix.skip hm
      | volume =>
        rw [contribution,ite_eq_right he,Nat.add_zero]
        exact Prefix.gap hm _
  · rw [increment,ite_eq_right hx,Nat.add_zero]
    have hm := D.miss x (Or.inl hx)
    cases p with
    | sites => exact D.site_miss x hx
    | tags => exact Prefix.skip hm
    | volume => exact Prefix.gap hm _

end Counter
end BSV2.Appendix.Gen.Emit.Grid
