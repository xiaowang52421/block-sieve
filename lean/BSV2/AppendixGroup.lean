import BSV2.AppendixSaving

/-!
Use W-row templates on an arbitrary number of independent rows. Only the
last bucket is padded. Splitting k digits into r and s positions permits
the template to act on all s-digit fibers, followed by the r-digit pass.
-/
namespace BSV2.Appendix
open Finset Matrix Boundary
variable {K X : Type} [CommRing K] {l W n k r s C G : ℕ} [NeZero l]

def bucket (hW : 1 ≤ W) (x : Fin n) : Fin (chunks n W) × Fin W :=
  (⟨x.val/W,(Nat.div_lt_iff_lt_mul hW).mpr (x.isLt.trans_le (chunk_cover n hW))⟩,
   ⟨x.val%W,Nat.mod_lt _ hW⟩)

def unbucket (q : Fin (chunks n W) × Fin W) : Option (Fin n) :=
  if h : W*q.1.val+q.2.val < n then some ⟨_,h⟩ else none

theorem unbucket_bucket (hW : 1 ≤ W) (x : Fin n) :
    unbucket (bucket hW x) = some x := by
  simp [unbucket,bucket,Nat.div_add_mod,x.isLt]

variable [Fintype X]

theorem parallel_pad {F : Phase K l} (hW : 1 ≤ W)
    (h : Feasible (parallel F W s) C) (X : Type) [Fintype X] :
    Feasible (fun (x : X × Plane l s → K) (p : X × Plane l s) => dft F (row x p.1) p.2)
      (chunks (Fintype.card X) W*C) := by
  let e := Fintype.equivFin X
  let m := chunks (Fintype.card X) W
  let get : Fin m × (Fin W × Plane l s) → Option (X × Plane l s) :=
    fun q => (unbucket (q.1,q.2.1)).map (fun u => (e.symm u,q.2.2))
  let put : X × Plane l s → Fin m × (Fin W × Plane l s) :=
    fun q => ((bucket hW (e q.1)).1,(bucket hW (e q.1)).2,q.2)
  have hp := ((h.replicate (J:=Fin m)).pre get).post put
  rw [Fintype.card_fin] at hp
  refine hp.congr fun x q => ?_
  have hrow : (fun z => read x (get ((bucket hW (e q.1)).1,(bucket hW (e q.1)).2,z))) =
      row x q.1 := by
    funext z
    change read x ((unbucket (bucket hW (e q.1))).map (fun u => (e.symm u,z))) = _
    rw [unbucket_bucket,Option.map_some,e.symm_apply_apply,read_some]
    rfl
  exact congrArg (fun g => dft F g q.2) hrow

noncomputable def indexSplit (r s : ℕ) : Fin r ⊕ Fin s ≃ Fin (r+s) :=
  Fintype.equivOfCardEq (by simp)

noncomputable def pairingSplit (l r s : ℕ) : Plane l (r+s) ≃ Plane l r × Plane l s :=
  (((indexSplit r s).symm.arrowCongr (Equiv.refl _))).trans (glue l (Fin r) (Fin s)).symm

omit [NeZero l] in
theorem dot_split (x y : Plane l (r+s)) :
    dot x y = dot (pairingSplit l r s x).1 (pairingSplit l r s y).1 +
      dot (pairingSplit l r s x).2 (pairingSplit l r s y).2 := by
  rw [← dot_glue (pairingSplit l r s x) (pairingSplit l r s y)]
  simp only [pairingSplit,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact (Equiv.sum_comp (indexSplit r s) (fun i => x i * y i)).symm

theorem matrix_split (F : Phase K l) (r s : ℕ) :
    chars F (Fin (r+s)) = (cartesian (chars F (Fin r)) (chars F (Fin s))).submatrix
      (pairingSplit l r s) (pairingSplit l r s) := by
  ext y x
  simp only [chars,cartesian,submatrix_apply,of_apply]
  rw [dot_split,χ_add]

theorem cartesian_two (F : Phase K l) (x : Plane l r × Plane l s → K) (p : Plane l r × Plane l s) :
    (cartesian (chars F (Fin r)) (chars F (Fin s))).mulVec x p =
      dft F (fun j => dft F (row x j) p.2) p.1 := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,dft]
  refine sum_congr rfl fun j _ => ?_
  rw [dft,mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc .. 

theorem direct_dft (F : Phase K l) (k : ℕ) :
    Feasible (I:=Plane l k) (dft F) (l^k*l^k) := by
  have h := Feasible.matrix (fun x y : Plane l k => χ F (dot x y))
  rw [plane_card] at h
  exact h

theorem join_digits {F : Phase K l}
    (hfront : Feasible (fun (x : Plane l r × Plane l s → K) (p : Plane l r × Plane l s) =>
      dft F (row x p.1) p.2) C)
    (hback : Feasible (I:=Plane l r) (dft F) G) :
    Feasible (I:=Plane l (r+s)) (dft F) (C+l^s*G) := by
  have ht := ((hback.replicate (J:=Plane l s)).input
    (fun p : Plane l s × Plane l r => (p.2,p.1))).post
      (fun p : Plane l r × Plane l s => (p.2,p.1))
  rw [plane_card] at ht
  have hu : Feasible (cartesian (chars F (Fin r)) (chars F (Fin s))).mulVec (C+l^s*G) :=
    (hfront.seq ht).congr fun x p => (cartesian_two F x p).symm
  let e := pairingSplit l r s
  refine ((hu.input e.symm).post e).congr fun x p => ?_
  have hx := submatrix_mulVec_equiv (cartesian (chars F (Fin r)) (chars F (Fin s))) x e e
  rw [← matrix_split,chars_mulVec] at hx
  exact congrFun hx.symm p

end BSV2.Appendix
