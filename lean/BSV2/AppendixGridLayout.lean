import BSV2.AppendixGridPrefix

/-!
Layout data for one paired stage of the tensor product. The only
closure condition is SparseCount.stable, valid both on the whole
grid and on the hit sets when the active axes are complementary.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

structure Layout (I : Fin G → Type) [∀ i, Fintype (I i)] where
  letters : Radix.Letters I
  pairs : Pairs I
  selected : Finset (Address I)
  whole : stable pairs selected

abbrev total (I : Fin G → Type) [∀ i, Fintype (I i)] := Fintype.card (Address I)

namespace Layout

omit [∀ i, DecidableEq (I i)] in
def full (C : Radix.Letters I) (Q : Pairs I) : Layout I :=
  ⟨C,Q,univ,stable_all _⟩

noncomputable def restrictTo (C : Radix.Letters I) (Q : Pairs I) {S : Finset (Address I)}
    {J : Finset (Fin G)} (hs : eligible S J) : Layout I :=
  ⟨C,restrict Q J,S,hs _ (restrict_confined Q J)⟩

variable (D : Layout I)

abbrev code := Radix.code D.letters
abbrev tags := kept D.pairs D.selected
abbrev Site := ↥D.selected
abbrev Node := ↥D.tags
abbrev V := D.selected.card
abbrev M := D.tags.card

def originAt (z : Tags D.pairs) :=
  SparseCount.decode D.pairs z (origin D.pairs z)

def siteKey (x : Address I) := (D.code x).val
def tagKey (z : Tags D.pairs) := D.siteKey (D.originAt z)
def scale (z : Tags D.pairs) := 2^(dim D.pairs z)
def siteCount (r : ℕ) := Prefix.count D.selected D.siteKey r
def tagCount (r : ℕ) := Prefix.count D.tags D.tagKey r
def volume (r : ℕ) := Prefix.mass D.tags D.tagKey D.scale r
def offset (z : Tags D.pairs) := D.volume (D.tagKey z)

omit [∀ i, DecidableEq (I i)] in
theorem siteInj : Function.Injective D.siteKey :=
  fun _ _ h => D.code.injective (Fin.ext h)

omit [∀ i, DecidableEq (I i)] in
theorem tagInj : Function.Injective D.tagKey :=
  fun _ _ h => (Sigma.mk.inj ((cubes D.pairs).symm.injective (D.siteInj h))).1

def index := Prefix.rank D.selected D.siteKey D.siteInj
def serial := Prefix.rank D.tags D.tagKey D.tagInj

omit [∀ i, DecidableEq (I i)] in
theorem index_bijective : Function.Bijective D.index := Prefix.bijective _ D.siteInj

theorem serial_bijective : Function.Bijective D.serial := Prefix.bijective _ D.tagInj

theorem mass_eq : ∑ z ∈ D.tags, D.scale z = D.V := cube_volume D.whole

theorem block_end (z : D.Node) : D.offset z.val + D.scale z.val ≤ D.V :=
  (Prefix.fits D.tagInj z.property D.scale).trans_eq D.mass_eq

theorem separated (x y : D.Node) (h : x ≠ y) :
    D.offset x.val + D.scale x.val ≤ D.offset y.val ∨
    D.offset y.val + D.scale y.val ≤ D.offset x.val := by
  rcases lt_or_gt_of_ne (mt (fun e => Subtype.ext (D.tagInj e)) h) with he|he
  · exact Or.inl (Prefix.disjoint D.tagInj x.property he D.scale)
  · exact Or.inr (Prefix.disjoint D.tagInj y.property he D.scale)

omit [∀ i, DecidableEq (I i)] in
theorem size_le : D.V ≤ total I := card_le_univ _

theorem blocks_le : D.M ≤ D.V := by
  rw [← D.mass_eq]
  exact card_eq_sum_ones _ |>.le.trans
    (sum_le_sum (fun z _ => Nat.one_le_two_pow))

theorem count_bounds (r : ℕ) :
    D.siteCount r ≤ D.V ∧ D.tagCount r ≤ D.M ∧ D.volume r ≤ D.V :=
  ⟨Prefix.max_count ..,Prefix.max_count ..,(Prefix.max_mass ..).trans_eq D.mass_eq⟩

theorem totals :
    D.siteCount (total I) = D.V ∧ D.tagCount (total I) = D.M ∧ D.volume (total I) = D.V :=
  ⟨Prefix.end_count (f:=D.siteKey) (fun _ => Fin.isLt _) _,
    Prefix.end_count (f:=D.tagKey) (fun _ => Fin.isLt _) _,
    (Prefix.end_mass (f:=D.tagKey) (fun _ => Fin.isLt _) _ _).trans D.mass_eq⟩

end Layout
end BSV2.Appendix.Gen.Emit.Grid
