import BSV2.Fibers

namespace BSV2.Tensor
open SparseCount Finset Row Coding
variable {R E X : Type} [CommRing R] [CommRing E] [Algebra R E] {G e : ℕ} {I : Fin G → Type}

/-- The sum transform on a Boolean cube in upper-triangular convention. -/
abbrev BoolGrid (t : ℕ) := Fin t → Fin 2

def shearPower (t : ℕ) (v : BoolGrid t → R) (y : BoolGrid t) :=
  ∑ x, if (∀ i, y i ≤ x i) then v x else 0

def digit (P : SparseCount.Pairing X)
    (z : Σ j : Fin P.size, Fin (2^(P.dim j))) := z.2.val

@[simp] theorem digit_mk (P : SparseCount.Pairing X) (j : Fin P.size) (u : Fin (2^(P.dim j))) :
    digit P ⟨j,u⟩ = u.val := rfl

def pairEntry (P : SparseCount.Pairing X) (y x : X) : Prop :=
  (P.split y).1 = (P.split x).1 ∧ digit P (P.split y) ≤ digit P (P.split x)

instance (P : SparseCount.Pairing X) (y x : X) : Decidable (pairEntry P y x) := by
  unfold pairEntry
  infer_instance

def pairOp (P : SparseCount.Pairing X) : Matrix X X E := Matrix.of fun y x => if pairEntry P y x then 1 else 0

def pairFamily (P : Pairs I) : Family I E := fun i => pairOp (P i)

def scoreBit (d a : ℕ) : ℤ := if d=0 then 0 else if a=0 then -1 else 1

def signAt (P : SparseCount.Pairing X) (x : X) := scoreBit (P.dim (P.split x).1) (digit P (P.split x))

def zeroAt (P : SparseCount.Pairing X) (j : Fin P.size) : X :=
  P.split.symm ⟨j,⟨0,by positivity⟩⟩

def lower (P : SparseCount.Pairing X) (x : X) := zeroAt P (P.split x).1

def pairPlan (P : Pairs I) : Layer I where
  shear := true
  w i := signAt (P i)
  move i := lower (P i)
  mono := id

theorem pair_move (P : SparseCount.Pairing X) {x y : X} (h : pairEntry P y x) :
    y=x ∨ (y=lower P x ∧ signAt P x=signAt P y+2) := by
  obtain ⟨⟨j,a⟩,rfl⟩ := P.split.symm.surjective x
  obtain ⟨⟨l,b⟩,rfl⟩ := P.split.symm.surjective y
  simp only [pairEntry,Equiv.apply_symm_apply,digit_mk] at h
  obtain ⟨he,hle⟩ := h
  subst l
  by_cases hab : b=a
  · subst b; exact Or.inl rfl
  have hl : b.val < a.val := lt_of_le_of_ne hle (mt Fin.ext hab)
  have hh : a.val < 2 := a.isLt.trans_le (by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (P.dim_le j))
  have hd : P.dim j ≠ 0 := by
    intro he
    have ha : a.val < 1 := a.isLt.trans_eq (by rw [he,pow_zero])
    omega
  have hb0 : b.val=0 := by omega
  have ha1 : a.val=1 := by omega
  right
  simp only [lower,signAt,Equiv.apply_symm_apply,digit_mk,scoreBit,ite_eq_right hd,hb0,ha1]
  refine ⟨?_,by decide⟩
  exact congrArg (fun z => P.split.symm ⟨j,z⟩) (Fin.ext hb0)

theorem score_sum (d : ℕ) (hd : d ≤ 1) :
    (∑ i : Fin (2^d), scoreBit d i.val) = 0 := by
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · simp [scoreBit]
  · simp [Fin.sum_univ_two,scoreBit]

theorem pair_balanced [∀ i,Fintype (I i)] (P : Pairs I) : (pairPlan P).Valid := by
  intro _
  constructor
  · intro i x
    change -1 ≤ signAt (P i) x ∧ signAt (P i) x ≤ 1
    unfold signAt scoreBit
    split_ifs <;> omega
  · intro i
    change (∑ x, signAt (P i) x) = 0
    rw [← Equiv.sum_comp (P i).split.symm,Fintype.sum_sigma]
    apply sum_eq_zero
    intro j _
    simpa only [signAt,Equiv.apply_symm_apply,digit_mk] using score_sum ((P i).dim j) ((P i).dim_le j)

theorem pair_live [∀ i,DecidableEq (I i)] (P : Pairs I) (B : PowerVec R E e) :
    Supported (pairPlan P) (B.expandMatrix (product (pairFamily P))) := by
  intro x y h
  have hh := mt (B.expand_zero y x) h
  rw [Layer.shear_link (by rfl)]
  intro i
  have ha := component_live _ _ _ hh i
  apply pair_move
  by_contra he
  exact ha (ite_eq_right he)

variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

noncomputable def shearStep (P : Pairs I) (B : PowerVec R E e) : Step I e R :=
  ⟨pairPlan P, B.expandMatrix (product (pairFamily P)), pair_balanced P,pair_live P B⟩

theorem trivial_pair [Fintype X] [DecidableEq X] :
    pairOp (E:=E) (Pairing.trivial X) = 1 := by
  ext i j
  rw [pairOp,Matrix.of_apply,Matrix.one_apply]
  have he : pairEntry (Pairing.trivial X) i j ↔ i=j := by
    change (Fintype.equivFin X i = Fintype.equivFin X j ∧ (0:ℕ) ≤ 0) ↔ _
    simp
  simp only [he]

theorem partial_pair (P : Pairs I) (J : Finset (Fin G)) :
    partialOp (pairFamily (E:=E) P) J = product (pairFamily (restrict P J)) := by
  unfold partialOp
  congr 1
  funext i
  by_cases hi : i ∈ J
  · simp [pairFamily,onlyOn,SparseCount.restrict,hi]
  · simp [pairFamily,onlyOn,SparseCount.restrict,hi,trivial_pair]

end BSV2.Tensor

