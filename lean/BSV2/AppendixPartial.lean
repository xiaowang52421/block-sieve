import BSV2.AppendixFibre

/-!
A single-column routing lemma. The source and target each transform only
the variable part of a coset. The intermediate coefficient can be nonzero
at just one pair of frequencies for a fixed pair of coset labels.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {X Y A D I J K : Type} [CommRing K] {l : ℕ} [NeZero l]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq D]

def wave (F : Phase K l) (s : X ≃ A × Vec l I) : Matrix X X K :=
  (cartesian (1 : Matrix A A K) (chars F I)).submatrix s s

def middle (s : X ≃ A × Vec l I) (t : X ≃ D × Vec l J)
    (u : D → Vec l I) (v : A → Vec l J) (W : A → D → K) : Matrix X X K :=
  Matrix.of fun j i => if (s i).2 = u (t j).1 ∧ (t j).2 = v (s i).1 then
    W (s i).1 (t j).1 else 0

omit [NeZero l] [DecidableEq A] [DecidableEq D] in
theorem middle_live (s : X ≃ A × Vec l I) (t : X ≃ D × Vec l J)
    (u : D → Vec l I) (v : A → Vec l J) (W : A → D → K) {i j : X}
    (h : middle s t u v W j i ≠ 0) :
    W (s i).1 (t j).1 ≠ 0 ∧ (s i).2 = u (t j).1 ∧ (t j).2 = v (s i).1 := by
  rw [middle,of_apply] at h
  split at h
  · next h' => exact ⟨h,h'⟩
  · contradiction

omit [NeZero l] in
theorem wave_apply (F : Phase K l) (s : X ≃ A × Vec l I) (y x : X) :
    wave F s y x = if (s y).1 = (s x).1 then χ F (dot (s y).2 (s x).2) else 0 := by
  simp only [wave,submatrix_apply,cartesian,chars,Matrix.one_apply,of_apply,
    ite_mul,one_mul,zero_mul]

variable [Fintype X] [DecidableEq X]

def send (F : Phase K l) (s : X ≃ A × Vec l I) (a : X → ZMod l) :=
  wave F s * diagonal fun x => χ F (a x)

def receive (F : Phase K l) (t : X ≃ D × Vec l J) (b : X → ZMod l) :=
  diagonal (fun y => χ F (b y)) * wave F t

omit [NeZero l] in
theorem send_apply (F : Phase K l) (s : X ≃ A × Vec l I) (a : X → ZMod l) (i x : X) :
    send F s a i x =
      (if (s i).1 = (s x).1 then χ F (dot (s i).2 (s x).2) else 0)*χ F (a x) := by
  rw [send,mul_diagonal,wave_apply]

omit [NeZero l] in
theorem receive_apply (F : Phase K l) (t : X ≃ D × Vec l J) (b : X → ZMod l) (y j : X) :
    receive F t b y j =
      χ F (b y)*(if (t y).1 = (t j).1 then χ F (dot (t y).2 (t j).2) else 0) := by
  rw [receive,diagonal_mul,wave_apply]

theorem factor_route (F : Phase K l) (s : X ≃ A × Vec l I) (t : X ≃ D × Vec l J)
    (u : D → Vec l I) (v : A → Vec l J) (W : A → D → K)
    (a b : X → ZMod l) (y x : X) :
    (receive F t b * (middle s t u v W * send F s a)) y x =
      W (s x).1 (t y).1 * χ F (a x + b y +
        dot (u (t y).1) (s x).2 + dot (v (s x).1) (t y).2) := by
  let p := s.symm ((s x).1,u (t y).1)
  let q := t.symm ((t y).1,v (s x).1)
  have hp : s p = ((s x).1,u (t y).1) := s.apply_symm_apply _
  have hq : t q = ((t y).1,v (s x).1) := t.apply_symm_apply _
  rw [Matrix.mul_apply,sum_eq_single_of_mem q (mem_univ _)]
  · rw [Matrix.mul_apply,sum_eq_single_of_mem p (mem_univ _)]
    · simp only [send_apply,receive_apply,middle,of_apply,hp,hq,and_self,ite_true,χ_add]
      rw [dot_comm (t y).2]
      ring
    · intro i _ hin
      by_cases he : (s i).1 = (s x).1
      · have hz : middle s t u v W q i = 0 := by
          by_contra hn
          have hu := (middle_live s t u v W hn).2.1
          rw [hq] at hu
          apply hin
          apply s.injective
          rw [hp]
          exact Prod.ext he hu
        rw [hz,zero_mul]
      · rw [send_apply,ite_eq_right he,zero_mul,mul_zero]
  · intro j _ hjn
    by_cases he : (t y).1 = (t j).1
    · rw [Matrix.mul_apply]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ => ?_)
      by_cases hi : (s i).1 = (s x).1
      · have hz : middle s t u v W j i = 0 := by
          by_contra hn
          have hv := (middle_live s t u v W hn).2.2
          rw [hi] at hv
          apply hjn
          apply t.injective
          rw [hq]
          exact Prod.ext he.symm hv
        rw [hz,zero_mul]
      · rw [send_apply,ite_eq_right hi,zero_mul,mul_zero]
    · rw [receive_apply,ite_eq_right he,mul_zero,zero_mul]

variable [DecidableEq I] [DecidableEq J] [Fintype A] [Fintype D]

omit [DecidableEq X] in
theorem fast_wave (F : Phase K l) (s : X ≃ A × Vec l I) :
    Fast F (Fintype.card X) (Fintype.card I) (wave F s) := by
  have h := (fast_chars F I).repeat_right (Nat.le_refl (Fintype.card A))
  rw [← vec_card l I,← Fintype.card_prod] at h
  exact h.relab s

theorem fast_send (F : Phase K l) (s : X ≃ A × Vec l I) (a : X → ZMod l) :
    Fast F (Fintype.card X) (Fintype.card I) (send F s a) :=
  (fast_wave F s).mul (fast_diagonal F (fun x => χ F (a x)) le_rfl)

theorem fast_receive (F : Phase K l) (t : X ≃ D × Vec l J) (b : X → ZMod l) :
    Fast F (Fintype.card X) (Fintype.card J) (receive F t b) := by
  have h := (fast_diagonal F (fun y => χ F (b y)) le_rfl).mul (fast_wave F t)
  rw [zero_add] at h
  exact h

omit [DecidableEq X] [DecidableEq I] [DecidableEq J] [Fintype A] [Fintype D]
  [DecidableEq A] [DecidableEq D] in
theorem fast_middle [Fintype Y] (F : Phase K l) (s : X ≃ A × Vec l I) (t : X ≃ D × Vec l J)
    (u : D → Vec l I) (v : A → Vec l J) (W : A → D → K)
    (key : A × D → Y) (hcard : Fintype.card Y ≤ Fintype.card X)
    (hk : ∀ a d a' d', W a d ≠ 0 → W a' d' ≠ 0 → key (a,d)=key (a',d') → a=a' ∧ d=d') :
    Fast F (Fintype.card X) 0 (middle s t u v W) := by
  refine fast_sparse F _ (fun p => key ((s p.2).1,(t p.1).1)) ?_ hcard
  intro j i j' i' h h' he
  obtain ⟨h0,hu,hv⟩ := middle_live s t u v W h
  obtain ⟨h0',hu',hv'⟩ := middle_live s t u v W h'
  obtain ⟨ha,hd⟩ := hk _ _ _ _ h0 h0' he
  exact ⟨t.injective (Prod.ext hd (hv.trans ((congrArg v ha).trans hv'.symm))),
    s.injective (Prod.ext ha (hu.trans ((congrArg u hd).trans hu'.symm)))⟩

end BSV2.Appendix
