import BSV2.RAMFactorData

/-! A row can be overwritten without touching the earlier rows. -/
namespace BSV2.RAM.Factors
open Boundary Finset
variable {m w : Mem} {A i x y p e v k q a r : ℕ}

def Fixed (m w : Mem) (A r : ℕ) :=
  ∀ z, A+1 ≤ z → z < line A (r+1) → w z = m z

theorem Row.fixed (h : Row m A i x y p e) (hf : Fixed m w A r) (hi : i ≤ r) :
    Row w A i x y p e := by
  constructor
  · rw [hf _ (by unfold line; omega) (by unfold line; omega),h.product]
  · rw [hf _ (by unfold line; omega) (by unfold line; omega),h.divisors]
  · rw [hf _ (by unfold line; omega) (by unfold line; omega),h.prime]
  · rw [hf _ (by unfold line; omega) (by unfold line; omega),h.exponent]

theorem Past.fixed (h : Past m A v k) (hf : Fixed m w A r) (hr : rank v k ≤ r) :
    Past w A v k := by
  refine ⟨h.first.fixed hf (by omega),
    fun q hq hu => (h.item q hq hu).fixed hf ((rank_mono _ hu).trans hr),?_,?_⟩
  · rw [hf _ (by unfold line; omega) (by unfold line; omega),h.lastProd]
  · rw [hf _ (by unfold line; omega) (by unfold line; omega),h.lastTau]

theorem Current.fixed (h : Current m A v k p a) (hf : Fixed m w A r)
    (hr : rank v k + used a ≤ r) (he : w A = m A) : Current w A v k p a := by
  refine ⟨h.toPast.fixed hf (by omega),he.trans h.count,fun ha => ?_⟩
  rw [used,ite_eq_right ha.ne'] at hr
  exact (h.top ha).fixed hf hr

theorem Book.fixed (h : Book m A v k) (hf : Fixed m w A r)
    (hr : rank v k ≤ r) (he : w A = m A) : Book w A v k :=
  ⟨h.toPast.fixed hf hr,he.trans h.count⟩

structure Posted (m w : Mem) (A i x y p e : ℕ) : Prop where
  count : w A = i
  row : Row w A i x y p e
  outside : ∀ z, z ≠ A → z < line A i ∨ line A i+4 ≤ z → w z = m z

theorem Posted.keeps (h : Posted m w A i x y p e) (hl : r ≤ A)
    {N : ℕ} (hu : line A i+4 ≤ r+N) : Keeps r N m w := by
  intro z hz
  unfold line at hu
  exact h.outside z (by omega) (by unfold line; omega)

theorem Posted.advance {g : ℕ} (h : Past m A v k)
    (hpost : Posted m w A (rank v k+1) (p^(g+1)*prefixProd v k)
      ((g+1+1)*tau (prefixProd v k)) p (g+1)) :
    Current w A v k p (g+1) := by
  have hf : Fixed m w A (rank v k) := fun z hl hu => hpost.outside z (by omega) (Or.inl hu)
  exact ⟨h.fixed hf le_rfl,by simpa [used] using hpost.count,fun _ => hpost.row⟩

def writeFour (m : Mem) (L x y p e : ℕ) :=
  write (write (write (write m L x) (L+1) y) (L+2) p) (L+3) e

theorem write_posted (m : Mem) (A i x y p e : ℕ) :
    Posted m (writeFour (write m A i) (line A i) x y p e) A i x y p e := by
  have ha : A < line A i := by unfold line; omega
  constructor
  · simp only [writeFour,write]
    split_ifs <;> first | rfl | omega
  · constructor <;> simp [writeFour,write]
  · intro z hz hr
    simp only [writeFour,write]
    split_ifs <;> first | rfl | omega

end BSV2.RAM.Factors
