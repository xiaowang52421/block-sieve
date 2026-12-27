import BSV2.Encoding

/-! Replace every ordinary short product by a polynomial product and complementary read. -/
namespace BSV2.Mixed
open BlockSieve.Digits Finset ArithmeticFunction
variable {R : Type*} [CommRing R]
variable {M n S t v : ℕ}

/-- No row of a class polynomial has a nonzero coefficient beyond its padded length. -/
theorem support (hv : 0 < v) (hm : 2*cardFactors v < M)
    (f : ℕ → R) {i : ℕ} (hi : M*v.divisors.card ≤ i) :
    encode M (axes v) f i = 0 := by
  have h' : 2*cardFactors (number (axes v)) < M := by rwa [number_eq hv]
  unfold encode bins
  apply sum_eq_zero
  intro j hj
  obtain ⟨hj',he⟩ := mem_filter.mp hj
  have h := code_lt (valid_axes v) h' (mem_range.mp hj')
  rw [he,volume_eq hv] at h
  exact (h.not_ge hi).elim

def classRow (M v : ℕ) (L : Labels n S) (f : ℕ → R) (a : ℕ) :=
  encode M (axes v) (masked n.sqrt L.A f a)

def extracted (M v : ℕ) (L : Labels n S) (f g : ℕ → R) (u t : ℕ) :=
  ∑ a ∈ range 64, ∑ b ∈ range 64, classWeight L t a b *
    plusMul (classRow M v L f a) (classRow M v L g b) (code M (axes v) u)

def mixedSite (M v : ℕ) (L : Labels n S) (f g : ℕ → R) (t : ℕ) :=
  let xs := axes v
  let D := volume xs
  ∑ u ∈ range D, if value xs (D-1-u) = t then extracted M v L f g u t else 0

theorem site_exact (hv : 0 < v) (hm : 2*cardFactors v < M)
    (L : Labels n S) (f g : ℕ → R) (t : ℕ) :
    mixedSite M v L f g t = repairedSite L f g t v := by
  unfold mixedSite repairedSite
  dsimp only
  rw [← sum_divisors hv]
  apply sum_congr rfl
  intro u hu
  have h := mem_range.mp hu
  rw [value_complement hv h]
  have e : extracted M v L f g u t = classProduct L f g (value (axes v) u) t := by
    unfold classProduct extracted classRow
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      congrArg (_ * ·) (exact_product hv hm h _ _)
  rw [e]

/-- A single evaluation at each v, with a direct rule for exceptional products. -/
def mixedFix (M : ℕ) (regular : ℕ → Bool) (L : Labels n S) (f g : ℕ → R) (t : ℕ) :=
  ∑ v ∈ window n S, if regular v then mixedSite M v L f g t else repairedSite L f g t v

theorem mixedFix_eq (M : ℕ) (regular : ℕ → Bool) (L : Labels n S)
    (hr : ∀ v ∈ window n S, regular v → 2*cardFactors v < M)
    (f g : ℕ → R) (t : ℕ) :
    mixedFix M regular L f g t = shortRepairs L f g t := by
  unfold mixedFix shortRepairs
  apply sum_congr rfl
  intro v hv
  have hp : 0 < v := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hv).1
  split
  · exact site_exact hp (hr v hv ‹_›) L f g t
  · rfl

theorem mixed_correct (M : ℕ) (regular : ℕ → Bool) (L : Labels n S)
    (hr : ∀ v ∈ window n S, regular v → 2*cardFactors v < M)
    {F G f g : ℕ → R} (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    OnTable n
      (fun q => join n F G (fastMain L (mass n F) (mass n G))
        (mixedFix M regular L (mass n F) (mass n G)) (n/q))
      (pref (dirMul f g)) := by
  intro q hq
  rw [funext (mixedFix_eq M regular L hr (mass n F) (mass n G)),pref_dir]
  exact usingLabels_exact hf hg L hq

/-- In the outer boxes, the same mixed order implements an exact reversed dot product. -/
theorem reversed_dot (hv : 0 < v) (f g : ℕ → R) :
    (∑ i ∈ range (volume (axes v)),
       f (value (axes v) i) * g (value (axes v) (volume (axes v)-1-i))) = dirMul f g v := by
  unfold dirMul
  rw [← sum_divisors hv]
  apply sum_congr rfl
  intro i hi
  rw [value_complement hv (mem_range.mp hi)]

end BSV2.Mixed

