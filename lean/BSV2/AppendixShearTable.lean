import BSV2.AppendixTwinRecipe

/-! The same finite expression generates all binary widths. At odd width
the redundant high input digit is forgotten, and just one output slice
is read. There is no circuit-level cost for these address maps. -/
namespace BSV2.Appendix.Gen
open Kernel Matrix Tensor
variable {K : Type} [CommRing K] {l t j k : ℕ} [NeZero l] {F : Phase K l}
  {T : Template K l} {α : ℝ}

abbrev ShearTable (K : Type) (t : ℕ) := PowerTable K (Fin 2) t
abbrev Paired (F : Phase K l) := Recipe F (cartesian (U K) (U K))

def interleave (P : PowerTable K Twin t) : ShearTable K (t+t) :=
  (P.pre (some ∘ Kernel.glue t)).post (Kernel.glue t).symm

theorem interleave_good {P : PowerTable K Twin t}
    (h : P.Good (power (cartesian (U K) (U K)) t).mulVec) :
    (interleave P).Good (power (U K) (t+t)).mulVec := by
  have he : power (U K) (t+t) =
      (power (cartesian (U K) (U K)) t).submatrix (Kernel.glue t).symm (Kernel.glue t).symm := by
    rw [power_split]
    ext i p
    simp [submatrix_apply]
  rw [he]
  exact ((h.input (Kernel.glue t)).post (Kernel.glue t).symm).congr
    fun x y => congrFun (submatrix_mulVec_equiv _ x _ (Kernel.glue t).symm).symm y

def clipDigit (P : ShearTable K (k+1)) : ShearTable K k :=
  let e : Fin 2 × BoolGrid k ≃ BoolGrid (k+1) := Fin.consEquiv (fun _ => Fin 2)
  (P.pre (fun x => some (e.symm x).2)).post (fun y => e (1,y))

theorem clipDigit_good {P : ShearTable K (k+1)}
    (h : P.Good (power (U K) (k+1)).mulVec) :
    (clipDigit P).Good (power (U K) k).mulVec := by
  let e : Fin 2 × BoolGrid k ≃ BoolGrid (k+1) := Fin.consEquiv (fun _ => Fin 2)
  apply ((h.input (fun x => (e.symm x).2)).post (fun y => e (1,y))).congr
  intro x y
  rw [power_entry,← Equiv.sum_comp e,Fintype.sum_prod_type,Fin.sum_univ_two,power_entry]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Fin.prod_univ_succ]
  have hi (d : Fin 2) (x : BoolGrid k) : e (d,x) = Fin.cons (α:=fun _ => Fin 2) d x := rfl
  simp only [hi,Fin.cons_zero,Fin.cons_succ]
  simp [U]

def extractWidth (h : t=k ∨ t=k+1) (P : ShearTable K t) : ShearTable K k :=
  if he : t=k then he ▸ P else clipDigit ((h.resolve_left he) ▸ P)

omit [CommRing K] in
theorem extractWidth_count (h : t=k ∨ t=k+1) (P : ShearTable K t) :
    (extractWidth h P).count = P.count := by
  unfold extractWidth
  split
  · next he => subst t; rfl
  · next he => have e := h.resolve_left he; subst t; rfl

theorem extractWidth_good (h : t=k ∨ t=k+1) {P : ShearTable K t}
    (hp : P.Good (power (U K) t).mulVec) :
    (extractWidth h P).Good (power (U K) k).mulVec := by
  unfold extractWidth
  split
  · next he => subst t; exact hp
  · next he => have e := h.resolve_left he; subst t; exact clipDigit_good hp

variable [DecidableEq K]

def shearTable (R : Paired F) (T : Template K l) (hA : 2 ≤ T.width)
    (hW : 1 ≤ T.rows) (k : ℕ) : ShearTable K k :=
  extractWidth (by omega) (interleave (R.table T hA hW ((k+1)/2)))

def shearCharge (R : Paired F) (T : Template K l) := 2*R.charge (coefficient l T)

variable [Fintype K]

theorem shearTable_correct (R : Paired F) (hl : 2 ≤ l) (hj : 1 ≤ j)
    (ht : Valid F j T) (ha : theta j ≤ α) (hα : 0 ≤ α) (k : ℕ) :
    let P := shearTable R T ht.1 ht.2.1 k
    P.Good (shearPower k) ∧
      (P.count:ℝ) ≤ shearCharge R T*(2:ℝ)^k*((k:ℝ)+1)^α := by
  obtain ⟨hp,hc⟩ := R.correct hl hj ht ha hα ((k+1)/2)
  dsimp only [shearTable,shearCharge]
  rw [← shear_eq,extractWidth_count]
  refine ⟨extractWidth_good _ (interleave_good hp),hc.trans ?_⟩
  rw [show Fintype.card Twin = 4 by simp [Twin]]
  push_cast
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,
    show (2:ℝ)*(R.charge (coefficient l T))*2^k=R.charge (coefficient l T)*(2:ℝ)^(k+1) by ring]
  have h1 : 2*((k+1)/2) ≤ k+1 := by omega
  have h2 : (k+1)/2 ≤ k := by omega
  gcongr
  norm_num

end BSV2.Appendix.Gen
