import BSV2.Shear

namespace BSV2.Tensor
open SparseCount Coding Row Finset
variable {R E X : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {G a e : ℕ} {I : Fin G → Type}

structure Mono (X E : Type) where
  perm : Equiv.Perm X
  scale : X → E

namespace Mono
def op [DecidableEq X] (T : Mono X E) : Matrix X X E :=
  Matrix.of (fun y x => if T.perm x=y then T.scale y else 0)

def idle (X E : Type) [CommRing E] : Mono X E where
  perm := Equiv.refl X
  scale _ := 1

theorem idle_op [DecidableEq X] : (idle X E).op = 1 := by
  ext i j
  simp [op,idle,Matrix.one_apply,eq_comm (a:=i)]
  congr 1

def parallel (T : ∀ i, Mono (I i) E) : Mono (Address I) E where
  perm := Equiv.piCongrRight (fun i => (T i).perm)
  scale x := ∏ i, (T i).scale (x i)

def plan (T : ∀ i, Mono (I i) E) : Layer I where
  shear := false
  w _ _ := 0
  move _ := id
  mono := (parallel T).perm

variable [∀ i, DecidableEq (I i)]
def axes (T : ∀ i, Mono (I i) E) : Family I E := fun i => (T i).op

theorem parallel_op (T : ∀ i, Mono (I i) E) :
    product (axes T) = (parallel T).op := by
  ext y x
  simp only [product_apply,axes,op,Matrix.of_apply,Fintype.prod_ite_zero,funext_iff]
  have he : (∀ i, (T i).perm (x i) = y i) ↔ (∀ i, (parallel T).perm x i = y i) := Iff.rfl
  by_cases h : ∀ i, (T i).perm (x i) = y i
  · rw [ite_eq_left h,ite_eq_left (he.mp h)]; rfl
  · rw [ite_eq_right h,ite_eq_right (mt he.mpr h)]

theorem live (T : ∀ i, Mono (I i) E) (B : PowerVec R E e) :
    Supported (plan T) (B.expandMatrix (product (axes T))) := by
  intro x y hx
  have h := mt (B.expand_zero y x) hx
  rw [parallel_op,op,Matrix.of_apply] at h
  exact (Layer.mono_link (by rfl) _ _).mpr (by
    change _ = (parallel T).perm _
    exact Eq.symm (Classical.byContradiction fun hn => h (ite_eq_right hn)))

def mask (T : ∀ i, Mono (I i) E) (J : Finset (Fin G)) : ∀ i, Mono (I i) E :=
  fun i => if i ∈ J then T i else idle (I i) E

theorem partial_eq (T : ∀ i, Mono (I i) E) (J : Finset (Fin G)) :
    partialOp (axes T) J = (parallel (mask T J)).op := by
  rw [← parallel_op]
  unfold partialOp
  congr 1
  funext i
  by_cases hi : i ∈ J <;> simp [mask,axes,onlyOn,hi,idle_op]

def step [∀ i, Fintype (I i)] (T : ∀ i, Mono (I i) E) (B : PowerVec R E e) : Step I e R :=
  ⟨plan T, B.expandMatrix (product (axes T)), (fun h => by cases h),live T B⟩

variable [Fintype X] [DecidableEq X]
theorem evaluate (T : Mono X E) (x : X → E) (y : X) :
    T.op.mulVec x y = T.scale y * x (T.perm.symm y) := by
  unfold Matrix.mulVec dotProduct
  simp [op,← Equiv.eq_symm_apply,ite_mul]

end Mono

def CheapScale (B : PowerVec R E e) (a : ℕ) :=
  ∀ z : E, Feasible (fun x => B.encode (z * B.decode x)) (a*e)

theorem scale_of_bilinear (B : PowerVec R E e) (h : Bilinear B.internalMul (a*e)) :
    CheapScale B a := by
  intro z
  apply (h.fix_left (B.encode z)).congr
  intro x i
  rw [PowerVec.internalMul,B.decode_encode]

theorem mono_selected [Fintype X] [DecidableEq X] (T : Mono X E) (B : PowerVec R E e)
    (h : CheapScale B a) (S : Finset X) :
    Feasible (selected (B.expandMatrix T.op) (S ×ˢ univ)) (∑ _ ∈ S, a*e) := by
  let row (y : X) (x : X × Fin e → R) := B.encode (T.scale y * B.unpack x (T.perm.symm y))
  have hr (y : X) : Feasible (row y) (a*e) :=
    (h (T.scale y)).input (fun j => (T.perm.symm y,j))
  obtain ⟨P,hP,hk⟩ := Feasible.stack_on (A:=fun _ => Fin e) S row (fun _ => a*e) (fun y _ => hr y)
  let sel (y : X × Fin e) : Option (Σ _ : X, Fin e) :=
    if y.1 ∈ S then some ⟨y.1,y.2⟩ else none
  refine ⟨P.seq (.finish sel),?_,by rw [Net.size_seq,Net.size,Nat.add_zero];exact hk⟩
  funext x i
  rw [Net.run_seq,Net.run,selected,B.expanded_action,PowerVec.pack,T.evaluate]
  by_cases hi : i.1 ∈ S
  · simp only [wires,sel,hi,ite_true,read_some,hP _ hi,mem_product,mem_univ,and_self]
    rfl
  · simp [wires,sel,hi]

end BSV2.Tensor

