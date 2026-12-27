import BSV2.AppendixMany

/-!
Reinterpret every extension coordinate as an independent input row.
This step multiplies the recursive call count and the number of rows by
the same rank. The target and all recursive transforms are over K.
-/
namespace BSV2.Appendix
open Matrix Finset
variable {K E I J X : Type} [CommRing K] [CommRing E] [Algebra K E] {c l A W σ f n : ℕ}
  [NeZero l]

def parallel (F : Phase K l) (W n : ℕ) (x : Fin W × Plane l n → K) (p : Fin W × Plane l n) :=
  dft F (row x p.1) p.2

def Rule (F : Phase K l) (A W σ : ℕ) : Prop :=
  ∃ C : ℕ, ∀ f T : ℕ, Feasible (I:=Plane l f) (dft F) T →
    Feasible (parallel F W (A*f)) (σ*(l^(A*f)/l^f)*T + C*l^(A*f))

omit [NeZero l] in
theorem lift_along [Fintype X] (B : PowerVec K E c) (U : Matrix X X K)
    (x : (J × X) × Fin c → K) (j : J) (y : X) (i : Fin c) :
    B.lift (along (U.map (algebraMap K E))) x ((j,y),i) =
      U.mulVec (fun z => x ((j,z),i)) y :=
  base_lift B U (fun p => x ((j,p.1),p.2)) y i

variable [Fintype I] [DecidableEq I]

noncomputable def digitOrder (I : Type) [Fintype I] (f : ℕ) :
    Fin f × I ≃ Fin (Fintype.card I*f) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm])

noncomputable def reshape (l : ℕ) (I : Type) [Fintype I] (f : ℕ) :
    Plane l (Fintype.card I*f) ≃ Columns f (Vec l I) :=
  ((digitOrder I f).symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry ..)

omit [DecidableEq I] in
theorem power_chars (F : Phase K l) (f : ℕ) :
    (power (chars F I) f).submatrix (reshape l I f) (reshape l I f) =
      chars F (Fin (Fintype.card I*f)) := by
  ext y x
  rw [submatrix_apply,power_apply,chars,chars,of_apply]
  simp only [of_apply,← χ_sum,dot]
  rw [← Equiv.sum_comp (digitOrder I f) (fun i => y i*x i),Fintype.sum_prod_type]
  rfl

theorem reshape_run (F : Phase K l) (f : ℕ) (x : Plane l (Fintype.card I*f) → K)
    (y : Plane l (Fintype.card I*f)) :
    (power (chars F I) f).mulVec (x ∘ (reshape l I f).symm) (reshape l I f y) = dft F x y := by
  have h := congrFun (submatrix_mulVec_equiv (power (chars F I) f) x
    (reshape l I f) (reshape l I f)) y
  rw [power_chars,chars_mulVec,Function.comp_apply] at h
  exact h.symm

variable [Fintype J]

noncomputable def lineOrder (J : Type) [Fintype J] (c : ℕ) : Fin (Fintype.card J*c) ≃ J × Fin c :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])

noncomputable def rowOrder (l c : ℕ) (J I : Type) [Fintype J] [Fintype I] (f : ℕ) :
    Fin (Fintype.card J*c) × Plane l (Fintype.card I*f) ≃ Batch J (Vec l I) f × Fin c where
  toFun p := (((lineOrder J c p.1).1,reshape l I f p.2),(lineOrder J c p.1).2)
  invFun q := ((lineOrder J c).symm (q.1.1,q.2),(reshape l I f).symm q.1.2)
  left_inv p := by simp
  right_inv q := by simp

theorem lifted_parallel (F : Phase K l) (B : PowerVec K E c)
    (x : Fin (Fintype.card J*c) × Plane l (Fintype.card I*f) → K)
    (p : Fin (Fintype.card J*c) × Plane l (Fintype.card I*f)) :
    B.lift (along (Spectrum.extend (algebraMap K E) (chars F I) f))
      (x ∘ (rowOrder l c J I f).symm) (rowOrder l c J I f p) =
    parallel F (Fintype.card J*c) (Fintype.card I*f) x p := by
  rw [Spectrum.extend,power_map]
  let e := lineOrder J c
  let y := (x ∘ (rowOrder l c J I f).symm)
  change B.lift (along ((power (chars F I) f).map (algebraMap K E))) y
    (((e p.1).1,reshape l I f p.2),(e p.1).2) = _
  rw [lift_along,parallel,← reshape_run (I:=I)]
  congr 2
  funext z
  change x (e.symm ((e p.1).1,(e p.1).2),(reshape l I f).symm z) = _
  rw [Prod.mk.eta,Equiv.symm_apply_apply]
  rfl

theorem Many.rule {F : Phase K l} {B : PowerVec K E c} (h : Many F B J (chars F I) n) :
    Rule F (Fintype.card I) (Fintype.card J*c) (n*c) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C,fun f T hT => ?_⟩
  have hw := hc f T hT
  rw [vec_card,← pow_mul] at hw
  have hu := (Feasible.input hw (rowOrder l c J I f).symm).post (rowOrder l c J I f)
  exact (hu.congr (lifted_parallel F B)).mono (by ring_nf; exact le_rfl)

end BSV2.Appendix
