import BSV2.AppendixGridTails

/-! The axis directory is compiled from G arities and a rectangular
table of matching rows. Ragged suffixes are never read. The stride
is updated from the preceding directory entry. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}

def first (h G : ℕ) := h+3*G
def extent (G F : ℕ) := 3*G+3*(G*F)
def blocksAt (h G F i : ℕ) := first h G+3*(i*F)

theorem blocks_step (h G F i : ℕ) :
    blocksAt h G F (i+1) = blocksAt h G F i+3*F := by
  unfold blocksAt
  rw [Nat.succ_mul i F,Nat.mul_add,Nat.add_assoc]

theorem blocks_end (h G F : ℕ) : blocksAt h G F G = h+extent G F := by
  unfold blocksAt first extent
  omega

theorem blocks_mono (h G F : ℕ) (hi : i ≤ j) : blocksAt h G F i ≤ blocksAt h G F j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)) _

structure Radices (I : Fin G → Type) [∀ i, Fintype (I i)] (m : Mem)
    (r F c : ℕ) : Prop where
  room : r+G ≤ c
  bound : ∀ i : Fin G, Radix.sizes I i ≤ F
  reads : ∀ i : Fin G, m (r+i.val) = Radix.sizes I i

structure Rows (C : Radix.Letters I) (M : ∀ i, Sync.Match (I i)) (m : Mem)
    (r a F c : ℕ) : Prop where
  arities : Radices I m r F c
  room : a+G*F ≤ c
  entries : ∀ i : Fin G, Read (C i) (M i) m (a+i.val*F)

theorem Radices.transfer (hr : Radices I m r F c) (hw : ∀ i < c, w i=m i) :
    Radices I w r F c :=
  ⟨hr.room,hr.bound,fun i => (hw _ ((Nat.add_lt_add_left i.isLt _).trans_le hr.room)).trans
    (hr.reads i)⟩

theorem Rows.site (hx : Rows C M m r a F c) (i : Fin G) :
    a+i.val*F+Radix.sizes I i ≤ c := by
  rw [Nat.add_assoc]
  have hu : i.val*F+Radix.sizes I i ≤ G*F := by
    apply le_trans (Nat.add_le_add_left (hx.arities.bound i) (i.val*F))
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  exact (Nat.add_le_add_left hu _).trans hx.room

theorem Rows.transfer (hx : Rows C M m r a F c) (hw : ∀ i < c, w i=m i) :
    Rows C M w r a F c :=
  ⟨hx.arities.transfer hw,hx.room,fun i =>
    (hx.entries i).transfer (fun j hj => hw j (hj.trans_le (hx.site i)))⟩

theorem stride_le (h : 0 < total I) (hi : total I ≤ B) (i : Fin G) :
    Radix.weight (Radix.sizes I) i ≤ B := by
  have hv : 0 < ∏ j, Radix.sizes I j := (Radix.size_eq I).symm ▸ h
  exact (Nat.le_mul_of_pos_right _ (Radix.active hv i)).trans
    ((Radix.weight_le hv i).trans ((Radix.size_eq I).le.trans hi))

theorem initial_weight (v : Fin G → ℕ) (i : Fin G) (h : i.val=0) :
    Radix.weight v i = 1 := by
  rw [Radix.weight_eq]
  apply prod_eq_one
  intro j _
  exact ite_eq_right (by omega)

theorem next_weight (v : Fin G → ℕ) (i j : Fin G) (h : i.val=j.val+1) :
    Radix.weight v i = v j * Radix.weight v j := by
  have he : (univ.filter fun z => z < i) = insert j (univ.filter fun z => z < j) := by
    ext z
    simp only [mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff,Fin.lt_def]
    omega
  rw [Radix.weight_eq,Radix.weight_eq,← prod_filter,← prod_filter,he,
    prod_insert (by simp)]

end BSV2.Appendix.Gen.Emit.Grid.Clock
