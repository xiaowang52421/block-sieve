import BSV2.ParallelDepth

namespace BSV2.Sync.Match
open SparseCount Tensor Finset
variable {E X : Type} [CommRing E] [Fintype X] [DecidableEq X] (M : Match X)

/-- Representatives are the targets of active pairs and the singletons. -/
def heads := univ.filter (fun i : X => ∀ j, M.get j ≠ some i)

noncomputable def label := (Fintype.equivFin ↥M.heads).symm

noncomputable def head (j : Fin (Fintype.card ↥M.heads)) := (M.label j).val

noncomputable def dim (j : Fin (Fintype.card ↥M.heads)) :=
  if M.get (M.head j) = none then 0 else 1

abbrev Bit (j : Fin (Fintype.card ↥M.heads)) := Fin (2^(M.dim j))

noncomputable def value (i : Sigma M.Bit) :=
  if i.2.val=0 then M.head i.1 else (M.get (M.head i.1)).getD (M.head i.1)

theorem dim_bound (j) : M.dim j ≤ 1 := by unfold dim; split <;> decide

theorem bit_bound {j} (x : M.Bit j) : x.val < 2 := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (M.dim_bound j)
  rw [pow_one] at h
  exact x.isLt.trans_le h

theorem second {j} {b : M.Bit j} (hb : b.val ≠ 0) :
    M.get (M.head j) = some (M.value ⟨j,b⟩) := by
  unfold value
  simp only [hb,ite_false]
  cases he : M.get (M.head j) with
  | none =>
    have hd : M.dim j = 0 := by simp [dim,he]
    have hh : b.val < 1 := b.isLt.trans_eq (by rw [hd,pow_zero])
    omega
  | some => rfl

theorem no_head (j i) : M.get i ≠ some (M.head j) :=
  (mem_filter.mp (M.label j).property).2 i

theorem head_inj : Function.Injective M.head := by
  intro i j h
  exact M.label.injective (Subtype.ext h)

theorem value_inj : Function.Injective M.value := by
  rintro ⟨j,u⟩ ⟨k,v⟩ h
  have he : j=k := by
    by_cases hu : u.val=0
    · by_cases hv : v.val=0
      · exact M.head_inj (by simpa [value,hu,hv] using h)
      · have hh := M.second hv
        rw [← h,show M.value ⟨j,u⟩ = M.head j from ite_eq_left hu] at hh
        exact (M.no_head j _ hh).elim
    · by_cases hv : v.val=0
      · have hh := M.second hu
        rw [h,show M.value ⟨k,v⟩ = M.head k from ite_eq_left hv] at hh
        exact (M.no_head k _ hh).elim
      · exact M.head_inj (M.once _ _ _ ((M.second hu).trans (congrArg some h)) (M.second hv))
  subst k
  have hv : u.val = 0 ↔ v.val = 0 := by
    constructor
    · intro hu
      by_contra hn
      have hh := M.second hn
      rw [← h,show M.value ⟨j,u⟩ = M.head j from ite_eq_left hu] at hh
      exact M.no_head j _ hh
    · intro hv
      by_contra hn
      have hh := M.second hn
      rw [h,show M.value ⟨j,v⟩ = M.head j from ite_eq_left hv] at hh
      exact M.no_head j _ hh
  have h1 := M.bit_bound u
  have h2 := M.bit_bound v
  exact congrArg (Sigma.mk _) (Fin.ext (by omega))

theorem value_onto : Function.Surjective M.value := by
  intro i
  by_cases h : ∀ j, M.get j ≠ some i
  · let x : ↥M.heads := ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    refine ⟨⟨M.label.symm x,⟨0,by positivity⟩⟩,?_⟩
    simp [value,head,x]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    have hj' : ∀ k, M.get k ≠ some j := by
      intro k hk
      have := M.free _ _ hk
      rw [hj] at this
      contradiction
    let x : ↥M.heads := ⟨j,mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
    let t := M.label.symm x
    have he : M.head t = j := by simp [head,t,x]
    have hd : M.dim t = 1 := by simp [dim,he,hj]
    refine ⟨⟨t,⟨1, by rw [hd];decide⟩⟩,?_⟩
    simp [value,he,hj]

noncomputable def paired : SparseCount.Pairing X where
  size := Fintype.card ↥M.heads
  dim := M.dim
  dim_le := M.dim_bound
  split := (Equiv.ofBijective M.value ⟨M.value_inj,M.value_onto⟩).symm

theorem on_value (j) (b : M.Bit j) : M.paired.split (M.value ⟨j,b⟩) = ⟨j,b⟩ :=
  (Equiv.ofBijective M.value ⟨M.value_inj,M.value_onto⟩).symm_apply_apply _

theorem row_iff {i x : X} : pairEntry M.paired i x ↔ i=x ∨ M.get i=some x := by
  obtain ⟨⟨j,u⟩,rfl⟩ := M.value_onto i
  obtain ⟨⟨k,v⟩,rfl⟩ := M.value_onto x
  simp only [pairEntry,M.on_value]
  change (j=k ∧ u.val ≤ v.val) ↔ _
  have hu := M.bit_bound u
  have hv := M.bit_bound v
  constructor
  · rintro ⟨rfl,hle⟩
    by_cases he : u=v
    · subst v;exact Or.inl rfl
    · have hh : u.val ≠ v.val := mt Fin.ext he
      right
      rw [show M.value ⟨j,u⟩ = M.head j from ite_eq_left (by omega : u.val=0)]
      exact M.second (by omega : v.val≠0)
  · rintro (he|he)
    · have hh := M.value_inj he
      cases hh
      exact ⟨rfl,le_rfl⟩
    · have h0 : u.val=0 := by
        by_contra hn
        have h1 := M.free _ _ (M.second hn)
        rw [he] at h1
        contradiction
      have h1 : v.val≠0 := by
        intro hh
        rw [show M.value ⟨k,v⟩ = M.head k from ite_eq_left hh] at he
        exact M.no_head _ _ he
      rw [show M.value ⟨j,u⟩ = M.head j from ite_eq_left h0] at he
      exact ⟨M.head_inj (M.once _ _ _ he (M.second h1)),by omega⟩

theorem matrix_apply (i j : X) : pairOp (E:=E) M.paired i j =
    (if i=j then 1 else 0) + (if M.get i=some j then 1 else 0) := by
  rw [pairOp,Matrix.of_apply]
  simp only [M.row_iff]
  by_cases h : i=j
  · subst j
    have he : M.get i ≠ some i := fun h => by have h' := M.free _ _ h;rw [h] at h';contradiction
    simp [he]
  · simp [h]

theorem matrix_eq (x : X → E) : (pairOp M.paired).mulVec x = M.act x := by
  funext i
  rw [Matrix.mulVec,dotProduct,act]
  simp only [M.matrix_apply,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul]
  cases M.get i <;> simp

end BSV2.Sync.Match

