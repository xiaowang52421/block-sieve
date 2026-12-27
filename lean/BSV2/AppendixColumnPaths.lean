import BSV2.AppendixAxisPath

/-! Explicit column factorizations for the forward and inverse transforms,
the paired chirp, and the two partial transforms at a rectangle. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K I J A D X Y : Type} [CommRing K] {l M : ℕ}

section
variable [NeZero l]

theorem path_fin (F : Phase K l) (n : ℕ) :
    Path F n (chars F (Fin n)) := by
  induction n with
  | zero =>
    have he : chars F (Fin 0) = 1 := by
      ext y x
      have h : y=x := Subsingleton.elim .. 
      rw [chars,of_apply,Matrix.one_apply,ite_eq_left h,dot]
      simp [χ_zero]
    rw [he]
    exact thin_one F
  | succ n ih =>
    let e : Plane l (n+1) ≃ ZMod l × Plane l n := (Fin.consEquiv fun _ => ZMod l).symm
    have h := ((path_digit F).product ih).reindex e e
    rw [add_comm 1] at h
    have ht : (cartesian (digitMatrix F) (chars F (Fin n))).submatrix e e =
        chars F (Fin (n+1)) := by
      ext y x
      simp only [e,submatrix_apply,cartesian,of_apply,Fin.consEquiv_symm_apply,
        digitMatrix,chars,dot]
      rw [Fin.sum_univ_succ (fun i => y i*x i),χ_add]
      rfl
    rwa [ht] at h

variable [Fintype I] [DecidableEq I]

theorem path_chars (F : Phase K l) (I : Type) [Fintype I] [DecidableEq I] :
    Path F (Fintype.card I) (chars F I) := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let u : Vec l I ≃ Plane l (Fintype.card I) := e.arrowCongr (Equiv.refl _)
  have h := (path_fin F _).reindex u u
  have ht : (chars F (Fin (Fintype.card I))).submatrix u u = chars F I := by
    ext y x
    change χ F (dot (u y) (u x)) = χ F (dot y x)
    exact congrArg (χ F) (Equiv.sum_comp e.symm (fun i => y i*x i))
  rwa [ht] at h

theorem path_dual (F : Phase K l) (I : Type) [Fintype I] [DecidableEq I] :
    Path F (Fintype.card I) (dual F I) := by
  let neg := Equiv.neg (Vec l I)
  let id := Equiv.refl (Vec l I)
  have h1 := (path_chars F I).reindex neg id
  have h2 := thin_diagonal F (fun _ : Vec l I => F.inv^Fintype.card I)
  have h := h2.mul h1
  have ht : diagonal (fun _ : Vec l I => F.inv^Fintype.card I) *
      (chars F I).submatrix neg id = dual F I := by
    ext y x
    rw [diagonal_mul]
    rfl
  rwa [ht,zero_add] at h

theorem path_full (F : Phase K l) (M : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    Path F (frameDim M (Fintype.card I)) (full F M I) := by
  rw [← coords_card]
  exact (path_chars F _).relab (chart l M I)

theorem path_back (F : Phase K l) (M : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    Path F (frameDim M (Fintype.card I)) (back F M I) := by
  rw [← coords_card]
  exact (path_dual F _).relab (chart l M I)

theorem path_paired (F : Phase K l) :
    Path F (2*Fintype.card I) (paired F I) := by
  rw [two_mul]
  exact (path_chars F I).product (path_chars F I)

variable [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]

omit [DecidableEq X] in
theorem path_wave (F : Phase K l) (s : X ≃ A × Vec l I) :
    Path F (Fintype.card I) (wave F s) :=
  (path_chars F I).repeat_right.relab s

theorem path_send (F : Phase K l) (s : X ≃ A × Vec l I) (a : X → ZMod l) :
    Path F (Fintype.card I) (send F s a) :=
  (path_wave F s).mul (thin_diagonal F (fun x => χ F (a x)))

theorem path_receive (F : Phase K l) (t : X ≃ D × Vec l J) (b : X → ZMod l) :
    Path F (Fintype.card J) (receive F t b) := by
  have h := (thin_diagonal F (fun y => χ F (b y))).mul (path_wave F t)
  rw [zero_add] at h
  exact h

omit [DecidableEq X] [DecidableEq I] [DecidableEq J] [Fintype A] [Fintype D]
  [DecidableEq A] [DecidableEq D] [NeZero l] in
theorem path_middle [Fintype Y] (F : Phase K l) (s : X ≃ A × Vec l I) (t : X ≃ D × Vec l J)
    (u : D → Vec l I) (v : A → Vec l J) (W : A → D → K)
    (key : A × D → Y) (hcard : Fintype.card Y ≤ Fintype.card X)
    (hk : ∀ a d a' d', W a d ≠ 0 → W a' d' ≠ 0 → key (a,d)=key (a',d') → a=a' ∧ d=d') :
    Path F 0 (middle s t u v W) := by
  refine thin F _ (fun p => key ((s p.2).1,(t p.1).1)) ?_ hcard
  intro j i j' i' h h' he
  obtain ⟨h0,hu,hv⟩ := middle_live s t u v W h
  obtain ⟨h0',hu',hv'⟩ := middle_live s t u v W h'
  obtain ⟨ha,hd⟩ := hk _ _ _ _ h0 h0' he
  exact ⟨t.injective (Prod.ext hd (hv.trans ((congrArg v ha).trans hv'.symm))),
    s.injective (Prod.ext ha (hu.trans ((congrArg u hd).trans hu'.symm)))⟩

end

variable [Fact l.Prime] [Fintype I] [DecidableEq I] {a : ZMod l}

theorem path_chirp (F : Phase K l) (ha : a ≠ 0) :
    Path F (2*Fintype.card I) (chirp F I a) := by
  have hs := (path_paired (I:=I) F).reindex (swapScale I ha) (Equiv.refl _)
  have h1 := thin_diagonal F (fun y : Duo l I => F.inv^Fintype.card I * sidePhase F a y)
  have h2 := thin_diagonal F (sidePhase (I:=I) F a)
  rw [chirp_factor F ha]
  simpa only [zero_add,add_zero,Equiv.coe_refl] using h1.mul (hs.mul h2)

theorem path_axisKernel (F : Phase K l) (u : Input l M) :
    Path F (2*(Fintype.card I+1)) (axisKernel F I u) := by
  by_cases h : u.2=0
  · rw [axisKernel,ite_eq_left h]
    exact (thin_one F).mono (Nat.zero_le _)
  rw [axisKernel,ite_eq_right h]
  have hk := path_chirp (I:=Option I) F h
  rw [Fintype.card_option] at hk
  exact hk.repeat_right.relab (extractDigits l I u.1)

variable {v w : Vec l I} {H : Space l I}

theorem path_enter (F : Phase K l) (S : Cut v H) (a : ZMod l) (M : ℕ) :
    Path F (2*(Fintype.card I+1)) (Cut.enter F S a M) := by
  have hx := path_send F (S.layout M) (S.phase a)
  rw [Space.both_card] at hx
  exact hx.mono (Nat.mul_le_mul_left _ H.rank_le)

theorem path_exit (F : Phase K l) (S : Cut v H) (a : ZMod l) (M : ℕ) :
    Path F (2*(Fintype.card I+1)) (Cut.exit F S a M) := by
  have hx := path_receive F (S.layout M) (S.phase a)
  rw [Space.both_card] at hx
  exact hx.mono (Nat.mul_le_mul_left _ H.rank_le)

theorem path_bridge (F : Phase K l) (S : Cut v H) (T : Cut w H.perp) (a : ZMod l) (j : Fin M) :
    Path F 0 (Cut.bridge F S T a j) :=
  path_middle F _ _ _ _ _ (Cut.linkKey S T j) (S.key_card T M) (Cut.link_inj F S T a j)

end BSV2.Appendix.Gen
