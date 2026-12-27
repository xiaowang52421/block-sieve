import BSV2.AppendixScaleFactoryCost

/-! Reversing the partial injection reverses the score at every letter.
The inverse below is a specification only. The scatter program computes
the physical encodings without a search or an inverse table as input. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G F N B r a t c i j : ℕ} {m v w : Mem}
variable {A : Type} {C : A ≃ Fin N} {M : Sync.Match A} {x y : A}

noncomputable def predecessor (M : Sync.Match A) (y : A) : Option A := by
  classical
  exact if h : ∃ x, M.get x=some y then some h.choose else none

theorem predecessor_iff : predecessor M y=some x ↔ M.get x=some y := by
  unfold predecessor
  split
  next h =>
    constructor
    · intro e
      exact (Option.some.inj e) ▸ h.choose_spec
    · intro hx
      exact congrArg some (M.once _ _ _ h.choose_spec hx)
  next h =>
    exact ⟨fun he => (by cases he),fun he => (h ⟨x,he⟩).elim⟩

theorem predecessor_none : predecessor M y=none ↔ primary M y := by
  constructor
  · intro h x hx
    rw [← predecessor_iff,h] at hx
    contradiction
  · intro h
    cases he : predecessor M y with
    | none => rfl
    | some x => exact (h x (predecessor_iff.mp he)).elim

noncomputable def flip (M : Sync.Match A) : Sync.Match A where
  get := predecessor M
  free y x hy := by
    have hx := predecessor_iff.mp hy
    apply predecessor_none.mpr
    intro z hz
    have hn := M.free _ _ hz
    rw [hx] at hn
    contradiction
  once _ _ _ hx hy :=
    Option.some.inj ((predecessor_iff.mp hx).symm.trans (predecessor_iff.mp hy))

theorem flip_some : (flip M).get y=some x ↔ M.get x=some y := predecessor_iff
theorem flip_none : (flip M).get y=none ↔ primary M y := predecessor_none

theorem primary_flip : primary (flip M) x ↔ M.get x=none := by
  constructor
  · intro h
    cases he : M.get x with
    | none => rfl
    | some y => exact (h y (flip_some.mpr he)).elim
  · intro h y hy
    rw [flip_some,h] at hy
    contradiction

variable [Fintype A] [DecidableEq A]

theorem transpose_pair {E : Type} [CommRing E] (M : Sync.Match A) :
    pairOp (E:=E) (flip M).paired=(pairOp M.paired).transpose := by
  ext x y
  rw [Matrix.transpose_apply,Sync.Match.matrix_apply,Sync.Match.matrix_apply]
  simp only [flip_some,eq_comm (a:=x) (b:=y)]

theorem sign_head (hx : primary M x) :
    signAt M.paired x=if M.get x=none then 0 else -1 := by
  let e := Fintype.equivFin A
  have hd : M.paired.dim (M.paired.split x).1=
      if encoded e M x=0 then 0 else 1 := primary_label e hx 1
  have hv : digit M.paired (M.paired.split x)=0 := primary_label e hx 2
  rw [signAt,hd,hv]
  cases he : M.get x <;> simp [encoded,he,scoreBit]

theorem sign_tail (hx : M.get x=some y) : signAt M.paired y=1 := by
  let e := Fintype.equivFin A
  have hd : M.paired.dim (M.paired.split y).1=1 := secondary_label e hx 1
  have hv : digit M.paired (M.paired.split y)=1 := secondary_label e hx 2
  rw [signAt,hd,hv]
  decide

theorem sign_flip (M : Sync.Match A) (x : A) :
    signAt (flip M).paired x = -signAt M.paired x := by
  cases h : M.get x with
  | some y =>
    have hn : primary M x := by
      intro z hz
      have he := M.free _ _ hz
      rw [h] at he
      contradiction
    rw [sign_tail (flip_some.mpr h),sign_head hn,h]
    simp
  | none =>
    rw [sign_head (primary_flip.mpr h)]
    cases he : (flip M).get x with
    | none => rw [sign_head (flip_none.mp he),h];simp
    | some z => rw [sign_tail (flip_some.mp he)];simp

variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

noncomputable def orient (neg : Bool) (T : ∀ i, Sync.Match (I i)) :=
  fun i => if neg then flip (T i) else T i

theorem signs_orient (neg : Bool) (T : ∀ i, Sync.Match (I i)) :
    Score.signs (pairs (orient neg T))=signed (Score.signs (pairs T)) neg := by
  cases neg
  · rfl
  · funext i x
    exact sign_flip _ _

end BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror
