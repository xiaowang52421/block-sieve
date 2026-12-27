import BSV2.AppendixKernel

/-!
After the correction, all row maps have coefficients in K. Row and digit
permutations cost no axis calls. The two diagonal factors that undo the
paired kernel also have zero normalized call count.
-/
namespace BSV2.Appendix
open Matrix Finset
variable {K E X Y J : Type} [CommRing K] [CommRing E] [Algebra K E]
  {l c n : ℕ} [NeZero l] {F : Phase K l} {B : PowerVec K E c}
  [Fintype X] [Fintype Y] [Fintype J]

def Many (F : Phase K l) (B : PowerVec K E c) (J : Type)
    (A : Matrix X X K) (n : ℕ) :=
  Can F B (Fintype.card X) (I:=Batch J X) (O:=Batch J X)
    (fun f => along (Spectrum.extend (algebraMap K E) A f)) n

namespace Many
variable {A : Matrix X X K}

omit [Fintype J] in
theorem reindex (h : Many F B J A n) (u v : Y ≃ X) :
    Many F B J (A.submatrix u v) n := by
  rw [Many,Fintype.card_congr u]
  have h1 := (Can.input h (O:=Batch J Y)
    (fun f p => (p.1,(columnsEquiv v f).symm p.2))).post (O:=Batch J Y)
    (fun f p => (p.1,columnsEquiv u f p.2))
  apply h1.congr
  intro f x y
  have hr : Spectrum.extend (algebraMap K E) (A.submatrix u v) f =
      (Spectrum.extend (algebraMap K E) A f).submatrix (columnsEquiv u f) (columnsEquiv v f) := rfl
  simp only [hr,along,submatrix_mulVec_equiv]
  rfl

theorem before [DecidableEq X] (h : Many F B J A n) {D : Matrix X X K}
    (hd : Fast F (Fintype.card X) 0 D) :
    Many F B J (A*D) n := by
  have h1 := (can_along B J hd).seq h
  rw [mul_zero,zero_add] at h1
  exact h1.congr fun _ _ _ => by simp only [along_mul,Spectrum.extend_mul]

theorem after [DecidableEq X] (h : Many F B J A n) {D : Matrix X X K}
    (hd : Fast F (Fintype.card X) 0 D) :
    Many F B J (D*A) n := by
  have h1 := Can.seq h (can_along B J hd)
  rw [mul_zero,add_zero] at h1
  exact h1.congr fun _ _ _ => by simp only [along_mul,Spectrum.extend_mul]

omit [Fintype J] in
theorem unwrap {s : X ≃ Y} {D : Matrix Y Y K} (h : Many F B J (D.submatrix s s) n) :
    Many F B J D n := by
  have h1 := h.reindex s.symm s.symm
  rwa [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] at h1

end Many

variable {I : Type} [Fintype I] [DecidableEq I]

theorem paired_of_chirp [Fact l.Prime] (h : Many F B J (chirp F I 1) n) :
    Many F B J (paired F I) n := by
  let e := Equiv.prodComm (Vec l I) (Vec l I)
  have h0 := h.reindex e (Equiv.refl _)
  rw [undo_chirp]
  rw [Equiv.coe_refl] at h0
  exact (h0.before (fast_diagonal F _ le_rfl)).after (fast_diagonal F _ le_rfl)

theorem many_full [Fact l.Prime] {M : ℕ} (h : Many F B J (allKernel F M I) n) :
    Many F B J (chars F (Coordinates M I)) n := by
  have h' := paired_of_chirp (Many.unwrap h)
  rw [paired_chars] at h'
  exact Many.unwrap h'

end BSV2.Appendix
