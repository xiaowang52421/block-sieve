import BSV2.AppendixDAGStack
import BSV2.AppendixGenerate
import BSV2.PadPower

/-!
A passive symbol splits one tensor power into a disjoint union over
binary masks. Both the mask order and the order of free symbols for each
mask are fixed. No extraction from the noncomputable flattening is used.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset Kernel
variable {K X : Type} [CommRing K] [Fintype X] {t : ℕ}

def littleMask (t : ℕ) : Finset (Fin t) ≃ (Fin t → Fin 2) where
  toFun s i := if i ∈ s then 1 else 0
  invFun x := univ.filter (fun i => x i=1)
  left_inv s := by ext i; by_cases h : i ∈ s <;> simp [h]
  right_inv x := by funext i; rcases (show x i=0 ∨ x i=1 by omega) with h|h <;> simp [h]

def maskOrder (t : ℕ) : Finset (Fin t) ≃ Fin (2^t) :=
  (littleMask t).trans (wordCode (Equiv.refl _) t)

abbrev support (t : ℕ) (a : Fin (2^t)) := (maskOrder t).symm a

def listed (s : Finset (Fin t)) : ↥s ≃ Fin s.card := (s.orderIsoOfFin rfl).toEquiv.symm

def extractSymbols (x : Columns t (Option X)) :
    Σ a : Fin (2^t), ↥(support t a) → X :=
  let a := maskOrder t (Kernel.active x)
  ⟨a,fun i => (x i.val).get (mem_filter.mp (show i.val ∈ Kernel.active x by
    simpa only [a,support,Equiv.symm_apply_apply] using i.property)).2⟩

omit [Fintype X] in
theorem extract_ok (x : Columns t (Option X)) :
    spread (support t (extractSymbols x).1) (extractSymbols x).2 = x := by
  funext i
  simp only [spread]
  split
  · exact Option.some_get _
  · next h =>
    have he : i ∉ Kernel.active x := by
      simpa only [extractSymbols,support,Equiv.symm_apply_apply] using h
    symm
    cases h' : x i
    · rfl
    · exact (he (mem_filter.mpr ⟨mem_univ _,by simp [h']⟩)).elim

abbrev PowerTable (K X : Type) (t : ℕ) := DAG K (Columns t X) (Columns t X)

def subOrder (s : Finset (Fin t)) (X : Type) :
    (↥s → X) ≃ Columns s.card X := Equiv.arrowCongr (listed s) (Equiv.refl X)

def subTable (s : Finset (Fin t)) (P : PowerTable K X s.card) :
    DAG K (Columns t (Option X)) (↥s → X) :=
  (P.pre (some ∘ spread s ∘ (subOrder s X).symm)).post (subOrder s X)

theorem subTable_good {A : Matrix X X K} (s : Finset (Fin t)) {P : PowerTable K X s.card}
    (h : P.Good (power A s.card).mulVec) :
    (subTable s P).Good (fun x => (onSubset A s).mulVec (x ∘ spread s)) := by
  let v := subOrder s X
  have he : (power A s.card).submatrix v v = onSubset A s := by
    ext y x
    rw [submatrix_apply,power_apply,← Equiv.prod_comp (listed s)]
    simp only [v,subOrder,Equiv.arrowCongr_apply,Function.comp_apply,
      Equiv.symm_apply_apply,Equiv.refl_apply]
    rfl
  rw [← he]
  exact ((h.input (spread s ∘ v.symm)).post v).congr (fun x y => congrFun
    (submatrix_mulVec_equiv _ (x ∘ spread s) v v).symm y)

def passive (P : ∀ t, PowerTable K X t) (t : ℕ) : PowerTable K (Option X) t :=
  (DAG.stack (O:=fun a => ↥(support t a) → X)
    (fun a => subTable (support t a) (P _))).post extractSymbols

omit [CommRing K] [Fintype X] in
theorem passive_count (P : ∀ t, PowerTable K X t) (t : ℕ) :
    (passive P t).count = ∑ s : Finset (Fin t), (P s.card).count :=
  Equiv.sum_comp (maskOrder t).symm (fun s => (P s.card).count)

theorem passive_good {A : Matrix X X K} {P : ∀ t, PowerTable K X t}
    (h : ∀ t, (P t).Good (power A t).mulVec) (t : ℕ) :
    (passive P t).Good (power (padded A) t).mulVec := by
  have hs := DAG.Good.stack (O:=fun a => ↥(support t a) → X)
    (fun a => subTable_good (support t a) (h _))
  refine (hs.post extractSymbols).congr ?_
  intro x y
  rw [← padded_row,extract_ok]

end BSV2.Appendix.Gen
