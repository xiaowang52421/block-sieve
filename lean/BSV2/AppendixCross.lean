import BSV2.AppendixGauge

/-!
A common kernel with label-specific permutations. The diagonal blocks
are exactly the axis operators. The off-diagonal blocks are allowed to
depend on both labels; the proved rectangle identity cancels them.
-/
namespace BSV2.Appendix
open Matrix Finset
variable {K X V I : Type} [CommRing K] {l M d : ℕ}

section Wires
variable [Fintype X] [DecidableEq X] [NeZero l]

theorem selected_matrix (U : Matrix X X K) (s t : X → X) :
    select t * (U * (select s).transpose) = U.submatrix t s := by
  ext y x
  rw [Matrix.mul_apply]
  simp only [select,of_apply,ite_mul,one_mul,zero_mul]
  rw [Fintype.sum_ite_eq,Matrix.mul_apply]
  simp only [transpose_apply,of_apply,mul_ite,mul_one,mul_zero]
  rw [Fintype.sum_ite_eq]
  rfl

theorem fast_select (F : Phase K l) (s : X → X) :
    Fast F (Fintype.card X) 0 (select s) := by
  refine fast_rows F _ (fun y x x' hx hx' => ?_) le_rfl
  have ha : s y=x := by by_contra h; exact hx (by simp [select,h])
  have hb : s y=x' := by by_contra h; exact hx' (by simp [select,h])
  exact ha.symm.trans hb

theorem fast_scatter (F : Phase K l) (s : X → X) :
    Fast F (Fintype.card X) 0 (select s).transpose := by
  refine fast_sparse F _ Prod.snd ?_ le_rfl
  rintro y x y' _ h h' rfl
  have ha : s x=y := by by_contra he; exact h (by simp [select,he])
  have hb : s x=y' := by by_contra he; exact h' (by simp [select,he])
  exact ⟨ha.symm.trans hb,rfl⟩

def common_reindex {F : Phase K l} {C : Route X V K} {U : Matrix X X K}
    (hU : Fast F (Fintype.card X) d U) (g : V → X → X)
    (h : ∀ v w, C v w = U.submatrix (g w) (g v)) : Common F C d where
  src := fun v => (select (g v)).transpose
  dst := fun w => select (g w)
  common := U
  src_cost := fun _ => fast_scatter .. 
  dst_cost := fun _ => fast_select .. 
  common_cost := hU
  eq := fun v w => (h v w).trans (selected_matrix ..).symm

end Wires

variable [Fintype I]

def active (j : Fin M) (x : Frame l M I) : Twins (Axis l I) := (extractPair l I j x).2

def passive (j : Fin M) (x : Frame l M I) : Twins (Rest l j) := (extractPair l I j x).1

def inPair (v : Vec l I) (j : Fin M) (x : Frame l M I) : Twins (Axis l I) :=
  (primary v (active j x).1,secondary v (active j x).2)

def adapted (j : Fin M) (v : Vec l I) (x : Frame l M I) :=
  (passive j x,prepend l I (inPair v j x).1,prepend l I (inPair v j x).2)

def crossing (x y : Twins (Axis l I)) : ZMod l :=
  pairing (x.1-y.1) (y.2-x.2)

theorem crossing_same {v : Vec l I} (hv : dot v v=0) (j : Fin M) (x y : Frame l M I) :
    crossing (inPair v j x) (inPair v j y) = crossing (active j x) (active j y) := by
  simp only [crossing,inPair,pair_sub_left,pair_sub,gauge_dual hv]

omit [Fintype I] in
theorem passive_eq (x y : Frame l M I) (j : Fin M) : passive j x = passive j y ↔
    (∀ i, i≠j → x.1.1 i=y.1.1 i) ∧ (∀ i, i≠j → x.2.1 i=y.2.1 i) := by
  simp only [passive,rest_pair,Prod.mk.injEq,funext_iff]
  exact ⟨fun h => ⟨fun i hi => h.1 ⟨i,hi⟩,fun i hi => h.2 ⟨i,hi⟩⟩,
    fun h => ⟨fun i => h.1 i.val i.property,fun i => h.2 i.val i.property⟩⟩

theorem dot_crossing (x y : Twins (Axis l I)) :
    dot (prepend l I x.1-prepend l I y.1) (prepend l I y.2-prepend l I x.2) =
      crossing x y := by
  rw [dot_sub_left,dot_sub,dot_sub,crossing,pair_sub_left,pair_sub,pair_sub,
    dot_prepend,dot_prepend,dot_prepend,dot_prepend]
  rfl

variable [Fact l.Prime]

def cross (F : Phase K l) (v w : Vec l I) (u : Input l M) : Matrix (Frame l M I) (Frame l M I) K :=
  if u.2=0 then 1 else
    (cartesian (1 : Matrix (Duo l (Other u.1)) (Duo l (Other u.1)) K)
      (chirp F (Option I) u.2)).submatrix (adapted u.1 w) (adapted u.1 v)

theorem cross_apply (F : Phase K l) (v w : Vec l I) (j : Fin M)
    {a : ZMod l} (ha : a≠0) (y x : Frame l M I) :
    cross F v w (j,a) y x =
      if passive j y=passive j x then F.inv^(Fintype.card I+1)*
        χ F (a⁻¹ * crossing (inPair v j x) (inPair w j y)) else 0 := by
  simp only [cross,ite_eq_right ha,submatrix_apply,adapted,cartesian,chirp,of_apply,
    Matrix.one_apply,Fintype.card_option,dot_crossing,ite_mul,one_mul,zero_mul]

variable [DecidableEq I]

theorem cross_same (F : Phase K l) {v : Vec l I} (hv : dot v v=0) (u : Input l M) :
    cross F v v u = axisKernel F I u := by
  by_cases h : u.2=0
  · rw [cross,axisKernel,ite_eq_left h,ite_eq_left h]
  obtain ⟨j,a⟩ := u
  change a≠0 at h
  ext y x
  rw [cross_apply F v v j h,crossing_same hv,axisKernel,ite_eq_right h,submatrix_apply,
      cartesian,of_apply,Matrix.one_apply,chirp,of_apply,Fintype.card_option]
  change _ = (if passive j y=passive j x then (1:K) else 0) *
    (F.inv^(Fintype.card I+1)*χ F (a⁻¹*dot
      (prepend l I (active j x).1 - prepend l I (active j y).1)
      (prepend l I (active j y).2 - prepend l I (active j x).2)))
  rw [dot_crossing,ite_mul,one_mul,zero_mul]

theorem fast_axis (F : Phase K l) (u : Input l M) :
    Fast F (Fintype.card (Frame l M I)) (2*(Fintype.card I+1)) (axisKernel F I u) := by
  by_cases h : u.2=0
  · rw [axisKernel,ite_eq_left h]
    exact (fast_one F le_rfl).mono (Nat.zero_le _)
  rw [axisKernel,ite_eq_right h]
  have hk := fast_chirp (I:=Option I) F h
  rw [Fintype.card_option] at hk
  have hu := hk.repeat_right (Nat.le_refl (Fintype.card (Duo l (Other u.1))))
  rw [← Fintype.card_prod] at hu
  exact hu.relab (extractDigits l I u.1)

def common_cross (F : Phase K l) (V : Type) (v : V → Vec l I) (u : Input l M) :
    Common F (fun i j => cross F (v i) (v j) u) (2*(Fintype.card I+1)) := by
  let g : V → Frame l M I → Frame l M I :=
    fun i x => if u.2=0 then x else (extractDigits l I u.1).symm (adapted u.1 (v i) x)
  refine common_reindex (fast_axis F u) g ?_
  intro i j
  by_cases h : u.2=0
  · ext y x
    simp [cross,axisKernel,h,g]
  · ext y x
    simp only [cross,axisKernel,ite_eq_right h,submatrix_apply,g,Equiv.apply_symm_apply]

end BSV2.Appendix
