import BSV2.AppendixScriptTable

/-! Direct row-major matrix table. The dense base cases need no search,
even when the reserve depends on a selected stage. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K X Y : Type} [CommRing K] {n m l k : ℕ}

def idJump (s : Y ≃ Fin m) : Jump s id where
  prev _ := none
  last y := some y
  prev_spec := by
    intro x i hi
    have e : i=x := hi.1
    exact (lt_irrefl _) (e ▸ hi.2)
  last_spec y := ⟨rfl,fun _ h => le_of_eq (congrArg (fun i => (s i).val) h)⟩

def previousDigit (s : X ≃ Fin n) (a : X) : Option X :=
  if h : (s a).val=0 then none else some (s.symm ⟨(s a).val-1,by omega⟩)

def finalDigit (s : X ≃ Fin n) : Option X :=
  if h : n=0 then none else some (s.symm ⟨n-1,by omega⟩)

def constantJump (s : X ≃ Fin n) : Jump s (fun _ => ()) where
  prev := previousDigit s
  last _ := finalDigit s
  prev_spec a := by
    unfold previousDigit
    split
    · next h => exact fun _ hi => (Nat.not_lt_zero _) (hi.2.trans_eq h)
    · next h =>
      refine ⟨⟨rfl,?_⟩,fun i hi => ?_⟩
      · rw [Equiv.apply_symm_apply];dsimp only;omega
      · rw [Equiv.apply_symm_apply];dsimp only;omega
  last_spec u := by
    unfold finalDigit
    split
    · next h => exact fun i _ => Nat.not_lt_zero _ ((s i).isLt.trans_eq h)
    · refine ⟨Subsingleton.elim ..,fun i _ => ?_⟩
      rw [Equiv.apply_symm_apply];dsimp only;omega

def dense (s : Y ≃ Fin m) (r : X ≃ Fin n) (D : Matrix Y X K) : DAG K X Y :=
  (scatter ((idJump s).prod (constantJump r)) (fun p => D p.1 p.2) Prod.snd).post
    (fun y => (y,()))

theorem dense_good [Fintype X] [Fintype Y] [DecidableEq Y]
    (s : Y ≃ Fin m) (r : X ≃ Fin n) (D : Matrix Y X K) :
    (dense s r D).Good D.mulVec := by
  refine ((scatter_good ((idJump s).prod (constantJump r)) (fun p => D p.1 p.2)
    Prod.snd).post (fun y => (y,()))).congr ?_
  intro x y
  simp only [scatterFn,Fintype.sum_prod_type,id_eq,Prod.mk.injEq,and_true]
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · simp only [ite_true];rfl
  · intro i _ hi;simp [hi]

variable [NeZero l]

def direct (F : Phase K l) (k : ℕ) : DAG K (Plane l k) (Plane l k) :=
  dense (planeOrder l k) (planeOrder l k) (chars F (Fin k))

theorem direct_good (F : Phase K l) (k : ℕ) : (direct F k).Good (dft F) :=
  dense_good _ _ _

theorem direct_count (F : Phase K l) (k : ℕ) : (direct F k).count=l^k*l^k := rfl

end BSV2.Appendix.Gen
