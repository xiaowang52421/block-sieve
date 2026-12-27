import BSV2.AppendixScaleAccumulator

/-! The axis preparation visits dimensions in increasing order. Its
two scalar words are the partially assembled source and the current
radix weight. The third state component is a power-basis vector. -/
namespace BSV2.Appendix.Product.Machine.Scale.Axis
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B L U l N n k a d p t u h r q w j i F G c g f o R : ℕ}
  {m s v z : Mem}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
  {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Mono (I i) E}
  {J : Finset (Fin G)} {x : Address I}


def prior (G k : ℕ) := (univ : Finset (Fin G)).filter (fun i => i.val<k)

theorem prefix_zero : prior G 0=∅ := by simp [prior]
theorem prefix_all : prior G G=univ := by ext i;simp [prior]
theorem prefix_current (i : Fin G) : i ∉ prior G i.val := by simp [prior]
theorem prefix_next (i : Fin G) : prior G (i.val+1)=insert i (prior G i.val) := by
  ext j
  simp only [prior,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
  omega

theorem digits (a x : Fin G → ℕ) :
    Radix.number a x=∑ i, x i*Radix.weight a i := by
  induction G with
  | zero => simp [Radix.number]
  | succ G ih =>
    rw [Radix.number,Fin.sum_univ_succ,Radix.weight_zero,mul_one,ih,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Radix.weight_succ,Fin.tail]
    ring

def base (I : Fin G → Type) [∀ i, Fintype (I i)] (k : ℕ) :=
  ∏ i ∈ prior G k, Radix.sizes I i

def sourcePart (C : Radix.Letters I) (x : Address I) (k : ℕ) :=
  ∑ i ∈ prior G k, (C i (x i)).val * Radix.weight (Radix.sizes I) i

def multiplier (M : ∀ i, Mono (I i) E) (x : Address I) (k : ℕ) :=
  ∏ i ∈ prior G k, (M i).scale (x i)

theorem base_eq (I : Fin G → Type) [∀ i, Fintype (I i)] (i : Fin G) :
    base I i.val=Radix.weight (Radix.sizes I) i := by
  rw [Radix.weight_eq,← Finset.prod_filter]
  rfl

theorem base_next (I : Fin G → Type) [∀ i, Fintype (I i)] (i : Fin G) :
    base I (i.val+1)=base I i.val * Radix.sizes I i := by
  rw [base,prefix_next,prod_insert (prefix_current i),mul_comm]
  rfl

theorem source_next (C : Radix.Letters I) (x : Address I) (i : Fin G) :
    sourcePart C x (i.val+1) =
      sourcePart C x i.val+(C i (x i)).val*base I i.val := by
  rw [sourcePart,prefix_next,sum_insert (prefix_current i),add_comm,base_eq]
  rfl

omit [∀ i, Fintype (I i)] in
theorem multiplier_next (M : ∀ i, Mono (I i) E) (x : Address I) (i : Fin G) :
    multiplier M x (i.val+1)=(M i).scale (x i)*multiplier M x i.val := by
  rw [multiplier,prefix_next,prod_insert (prefix_current i)]
  rfl

theorem source_last (C : Radix.Letters I) (x : Address I) :
    sourcePart C x G=(Radix.code C x).val := by
  rw [sourcePart,prefix_all,Radix.code_val,digits]

theorem source_lt (C : Radix.Letters I) (x : Address I) (k : ℕ) :
    sourcePart C x k<total I := by
  have h : sourcePart C x k≤sourcePart C x G := by
    rw [sourcePart,sourcePart,prefix_all]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [source_last] at h
  exact h.trans_lt (Fin.isLt _)

theorem positions (h : 0<total I) (i : Fin G) :
    0<base I i.val ∧ base I i.val*Radix.sizes I i≤total I ∧ 0<Radix.sizes I i := by
  have h' : 0<∏ j, Radix.sizes I j := by rw [Radix.size_eq];exact h
  rw [base_eq]
  exact ⟨Radix.weight_pos h' i,(Radix.weight_le h' i).trans_eq (Radix.size_eq _),
    Radix.active h' i⟩

end BSV2.Appendix.Product.Machine.Scale.Axis
