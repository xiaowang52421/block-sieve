import BSV2.AppendixDirectTable

/-! The actual padded prefix of complete batches, then the fringe pass.
The address equivalences use explicit digit concatenation throughout. -/
namespace BSV2.Appendix.Gen
open Matrix Finset Boundary
variable {K : Type} [CommRing K] {l r s W : ℕ} [NeZero l] {F : Phase K l}

def frontInput (r : ℕ) (q : Fin (chunks (l^r) W) × (Fin W × Plane l s)) :
    Option (Plane l r × Plane l s) :=
  (unbucket (q.1,q.2.1)).map (fun u => ((planeOrder l r).symm u,q.2.2))

def frontOutput (hW : 1 ≤ W) (q : Plane l r × Plane l s) :=
  let z := bucket hW (planeOrder l r q.1)
  (z.1,z.2,q.2)

def padRows (hW : 1 ≤ W) (r : ℕ)
    (Q : DAG K (Fin W × Plane l s) (Fin W × Plane l s)) :
    DAG K (Plane l r × Plane l s) (Plane l r × Plane l s) :=
  ((Q.tile (Equiv.refl (Fin (chunks (l^r) W)))).pre (frontInput r)).post (frontOutput hW)

theorem padRows_good (hW : 1 ≤ W) (r : ℕ)
    {Q : DAG K (Fin W × Plane l s) (Fin W × Plane l s)}
    (h : Q.Good (parallel F W s)) :
    (padRows hW r Q).Good (fun x q => dft F (row x q.1) q.2) := by
  refine (((h.tile (Equiv.refl (Fin (chunks (l^r) W)))).pre
    (frontInput r)).post (frontOutput hW)).congr ?_
  intro x q
  let z := bucket hW (planeOrder l r q.1)
  have he : (fun i => read x (frontInput r (z.1,z.2,i))) = row x q.1 := by
    funext i
    change read x ((unbucket (bucket hW (planeOrder l r q.1))).map
      (fun u => ((planeOrder l r).symm u,i))) = _
    rw [unbucket_bucket,Option.map_some,Equiv.symm_apply_apply,read_some]
    rfl
  exact congrArg (fun u => dft F u q.2) he

def separate (l r s : ℕ) : Plane l (r+s) ≃ Plane l r × Plane l s :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (glue l (Fin r) (Fin s)).symm

omit [NeZero l] in
theorem dot_separate (x y : Plane l (r+s)) :
    dot x y = dot (separate l r s x).1 (separate l r s y).1 +
      dot (separate l r s x).2 (separate l r s y).2 := by
  rw [← dot_glue (separate l r s x) (separate l r s y)]
  simp only [separate,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact (Equiv.sum_comp finSumFinEquiv (fun i => x i * y i)).symm

theorem separated_matrix (F : Phase K l) (r s : ℕ) :
    chars F (Fin (r+s)) = (cartesian (chars F (Fin r)) (chars F (Fin s))).submatrix
      (separate l r s) (separate l r s) := by
  ext y x
  simp only [chars,cartesian,submatrix_apply,of_apply]
  rw [dot_separate,χ_add]

def backPass (F : Phase K l) (r s : ℕ) :
    DAG K (Plane l r × Plane l s) (Plane l r × Plane l s) :=
  (((direct F r).tile (planeOrder l s)).pre (some ∘ Prod.swap)).post Prod.swap

def joinPass (F : Phase K l)
    (Q : DAG K (Plane l r × Plane l s) (Plane l r × Plane l s)) :
    DAG K (Plane l (r+s)) (Plane l (r+s)) :=
  ((Q.seq (backPass F r s)).pre (some ∘ (separate l r s).symm)).post (separate l r s)

theorem join_good (F : Phase K l)
    {Q : DAG K (Plane l r × Plane l s) (Plane l r × Plane l s)}
    (h : Q.Good (fun x q => dft F (row x q.1) q.2)) :
    (joinPass F Q).Good (dft F) := by
  have h1 := (((direct_good F r).tile (planeOrder l s)).input Prod.swap).post Prod.swap
  have h2 := (h.seq h1).congr (fun x p => (cartesian_two F x p).symm)
  let e := separate l r s
  refine ((h2.input e.symm).post e).congr ?_
  intro x p
  have hs := submatrix_mulVec_equiv (cartesian (chars F (Fin r)) (chars F (Fin s))) x e e
  rw [show e=separate l r s from rfl,← separated_matrix,chars_mulVec] at hs
  exact congrFun hs.symm p

theorem join_count (F : Phase K l) (hW : 1 ≤ W) (r : ℕ)
    (Q : DAG K (Fin W × Plane l s) (Fin W × Plane l s)) :
    (joinPass F (padRows hW r Q)).count = chunks (l^r) W * Q.count + l^s*(l^r*l^r) := rfl

end BSV2.Appendix.Gen
