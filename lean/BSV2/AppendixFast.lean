import BSV2.AppendixTensor

/-!
A cost interface for a single column matrix raised to f tensor copies. An
axis call means volume / l^f copies of the recursive f-digit transform.
Overhead is uniform in f and independent of the recursive budget.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {K X Y Z X' Y' W : Type} [CommRing K] {l v c d : ℕ} [NeZero l]

def Fast (F : Phase K l) (v c : ℕ) [Fintype X] (A : Matrix Y X K) : Prop :=
  ∃ C : ℕ, ∀ f T : ℕ, Feasible (I:=Plane l f) (dft F) T →
    Feasible (power A f).mulVec (c*(v^f/l^f)*T+C*v^f)

namespace Fast
variable {F : Phase K l} [Fintype X] {A : Matrix Y X K}

theorem mono (h : Fast F v c A) (hc : c ≤ d) : Fast F v d A := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun f T ht => (h f T ht).mono (by gcongr)⟩

theorem mul [Fintype Y] {B : Matrix Z Y K} (hb : Fast F v d B) (ha : Fast F v c A) :
    Fast F v (d+c) (B*A) := by
  obtain ⟨C,h⟩ := ha
  obtain ⟨D,g⟩ := hb
  refine ⟨D+C,fun f T ht => ?_⟩
  exact (((h f T ht).seq (g f T ht)).congr fun x y =>
    congrFun (power_mulVec B A f x).symm y).mono (by ring_nf; exact le_rfl)

theorem reindex [Fintype X'] (h : Fast F v c A) (r : Y' ≃ Y) (s : X' ≃ X) :
    Fast F v c (A.submatrix r s) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun f T ht => ?_⟩
  rw [power_submatrix]
  exact (((h f T ht).input (columnsEquiv s f).symm).post (columnsEquiv r f)).congr
    fun x y => congrFun (submatrix_mulVec_equiv _ x _ _).symm y

end Fast

section Sparse
variable [Fintype X] [Fintype Y]

omit [NeZero l] in
theorem feasible_sparse [DecidableEq K] (A : Matrix Y X K) :
    Feasible A.mulVec ((univ : Finset (Y × X)).filter fun p => A p.1 p.2 ≠ 0).card := by
  have h := Feasible.sparse_rows (fun y => univ.filter fun x => A y x ≠ 0)
    (fun y x => A y x) (fun _ x => some x)
  refine (h.congr fun x y => ?_).mono ?_
  · simp only [read_some,Matrix.mulVec,dotProduct]
    exact sum_filter_of_ne fun i _ hne he => hne (by rw [he,zero_mul])
  · simp only [card_filter,Fintype.sum_prod_type]
    exact le_rfl

/-- An injective address key for nonzero single-column entries suffices.
Each f-column entry is keyed by its f single-column keys. -/
theorem fast_sparse [Fintype W] (F : Phase K l) (A : Matrix Y X K)
    (key : Y × X → W) (hk : ∀ y x y' x', A y x ≠ 0 → A y' x' ≠ 0 →
      key (y,x) = key (y',x') → y=y' ∧ x=x') (hw : Fintype.card W ≤ v) :
    Fast F v 0 A := by
  classical
  refine ⟨1,fun f _T _ht => (feasible_sparse (power A f)).mono ?_⟩
  rw [zero_mul,zero_mul,zero_add,one_mul]
  let pack := fun p : Columns f Y × Columns f X => fun i => key (p.1 i,p.2 i)
  have hbound : (univ : Finset (Columns f W)).card ≤ v^f := by
    rw [card_univ,Fintype.card_pi_const]
    exact Nat.pow_le_pow_left hw _
  refine (card_le_card_of_injOn pack (fun _ _ => mem_univ _) ?_).trans hbound
  rintro ⟨y,x⟩ hp ⟨y',x'⟩ hq he
  have h1 : ∀ i, A (y i) (x i) ≠ 0 := fun i hi =>
    (mem_filter.mp hp).2 (prod_eq_zero (mem_univ i) hi)
  have h2 : ∀ i, A (y' i) (x' i) ≠ 0 := fun i hi =>
    (mem_filter.mp hq).2 (prod_eq_zero (mem_univ i) hi)
  have h3 := fun i => hk _ _ _ _ (h1 i) (h2 i) (congrFun he i)
  exact Prod.ext (funext fun i => (h3 i).1) (funext fun i => (h3 i).2)

theorem fast_rows (F : Phase K l) (A : Matrix Y X K)
    (hk : ∀ y x x', A y x ≠ 0 → A y x' ≠ 0 → x=x') (hw : Fintype.card Y ≤ v) :
    Fast F v 0 A := by
  refine fast_sparse F A Prod.fst ?_ hw
  rintro y x _ x' h h' rfl
  exact ⟨rfl,hk y x x' h h'⟩

theorem fast_diagonal [DecidableEq X] (F : Phase K l) (g : X → K) (hx : Fintype.card X ≤ v) :
    Fast F v 0 (diagonal g) := by
  refine fast_rows F _ (fun y x x' h h' => ?_) hx
  exact (not_ne_iff.mp (fun he => h (diagonal_apply_ne _ he))).symm.trans
    (not_ne_iff.mp (fun he => h' (diagonal_apply_ne _ he)))

theorem fast_one [DecidableEq X] (F : Phase K l) (hx : Fintype.card X ≤ v) :
    Fast F v 0 (1 : Matrix X X K) := by
  refine fast_rows F _ (fun y x x' h h' => ?_) hx
  simp only [Matrix.one_apply] at h h'
  split_ifs at * <;> grind

end Sparse
end BSV2.Appendix
