import BSV2.ListedGridGenerate
import BSV2.ListedGridRank
import BSV2.ShearEquivalence
import BSV2.LocalBudget

/-! Uniform dense listing theorem. Only the effective axis queries, monic presentation, slice indices and original local tables are input to the assembler. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid Bank Coding VDense Cost
noncomputable section
variable {α K : ℝ} [Fact (1<b)]

def DenseBound (b : ℕ) [Fact (1<b)] (α K : ℝ) (u : ℕ) :=
  ∃ s₀ : ℕ, ∃ W : UniformShear b α,
    ∀ {A : Type} {Γ : Scope A} {g d n k t s L : A → ℕ} {c r : ℕ}
      {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)] [∀ x i, DecidableEq (J x i)]
      {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
      {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
      {ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x)))}
      {axes : ∀ x, Finset (Fin (g x))} {sel : ∀ x, Fin (d x) ≃ ↥(axes x)},
      LocalTables h E ps → SelectsAxes Γ d g (fun x i => (sel x i).val) →
      Calc Γ d → Calc Γ n → Calc Γ k →
      (∀ x, k x+n x ≤ (ps x).length) →
      (∀ x i, 0 < Fintype.card (J x i)) →
      Wide Γ.toFrame (fun x => Fintype.card (Address (J x))) →
      Read Γ t → (∀ x, Γ.free x≤t x) →
      (∀ x, s₀ ≤ s x) → (∀ x, RankBound K (s x) (Q x).natDegree (L x)) →
      (∀ x, n x≤ell (s x)^u) → (∀ x, ell (s x) ≤ Γ.control x) →
      (∀ x, Γ.words x ≤ (s x+2)^c) →
      (∀ x, Γ.control x ≤ LocalBase (s x) (Q x).natDegree (L x)^r) →
      Listed W E U ps sel k n s L t u

theorem dense_of_shear (u : ℕ) (hK : 0 ≤ K)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (hα : 0 ≤ α) (W : UniformShear b α) :
    DenseBound b α K u := by
  obtain ⟨s₀,h₀⟩ := Filter.eventually_atTop.mp (rank_limit hK)
  refine ⟨s₀,W,?_⟩
  intro A Γ g d n k t s L c r J _ _ U h Q E ps axes sel v cs cd cn ck hk ha hw ht he hs hr hn hC hW hR
  have sn : Short Γ.toFrame n := ⟨u,fun x => (hn x).trans (Nat.pow_le_pow_left (hC x) u)⟩
  exact (builds (sel:=sel) W hl hz v cs cd cn sn ck hk ha hw ht he hα
    (fun x => (h₀ _ (hs x)).1) (fun x => (h₀ _ (hs x)).2 _ _ (hr x)) hn).listed hW hR

theorem dense_of_listing (u : ℕ) (hK : 0 ≤ K)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (hα : 0 ≤ α) (hu : α ≤ 1) (W : GeneratedShear b α) :
    DenseBound b α K u := by
  obtain ⟨V⟩ := W.source hu
  exact dense_of_shear u hK hl hz hα V

variable {p ν : ℕ} [Fact (1<p^(ν+1))]

theorem dense_prime_power (u : ℕ) (hK : 0 ≤ K)
    (hp : p.Prime) (hα : 1/2 < α) : DenseBound (p^(ν+1)) α K u := by
  obtain ⟨V⟩ := shear_primePower hp ν hα
  obtain ⟨z,hz⟩ := (Cost.radix_unit ν hp).exists_right_inv
  exact dense_of_shear u hK (Cost.radix_choice p) ((mul_comm _ _).trans hz) (by linarith) V

theorem dense_prime_power_of_listing (u : ℕ) (hK : 0 ≤ K)
    (hp : p.Prime) (hα : 1/2 ≤ α) (hu : α ≤ 1) (W : GeneratedShear (p^(ν+1)) α) :
    DenseBound (p^(ν+1)) α K u := by
  obtain ⟨z,hz⟩ := (Cost.radix_unit ν hp).exists_right_inv
  exact dense_of_listing u hK (Cost.radix_choice p) ((mul_comm _ _).trans hz) (by linarith) hu W

end

end BSV2.RAM.Gen.ListedGrid
