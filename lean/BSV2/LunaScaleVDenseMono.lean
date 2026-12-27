import BSV2.Dense

/-! A monomial layer routes one extension vector to each output address.
The scalar routines may vary with the address. -/
namespace BSV2.Tensor.VDense

open Finset SparseCount Coding
variable {R E X : Type} [CommRing R] [CommRing E] [Algebra R E]
  [Fintype X] [DecidableEq X] {e k : ℕ}

/-- Route the input at the inverse permutation to the scalar routine. -/
def monoRows (T : Mono X E) (L : X → (Fin e → R) → Fin e → R)
    (v : X × Fin e → R) (x : X × Fin e) :=
  L x.1 (fun j => v (T.perm.symm x.1,j)) x.2

theorem monoRows_eq (B : PowerVec R E e) (T : Mono X E)
    (L : X → (Fin e → R) → Fin e → R)
    (hL : ∀ x v, L x v = B.encode (T.scale x * B.decode v)) :
    monoRows T L = (B.expandMatrix T.op).mulVec := by
  funext v x
  rw [B.expanded_action]
  change L x.1 (fun j => v (T.perm.symm x.1,j)) x.2 =
    (B.encode ((T.op.mulVec (B.unpack v)) x.1)) x.2
  rw [T.evaluate, hL]
  rfl

/-- Only the selected output rows are materialized. -/
theorem monoRows_selected (B : PowerVec R E e) (T : Mono X E)
    (L : X → (Fin e → R) → Fin e → R) (S : Finset X)
    (hL : ∀ x v, L x v = B.encode (T.scale x * B.decode v))
    (hcost : ∀ x ∈ S, Feasible (L x) k) :
    Feasible (selected (B.expandMatrix T.op) (S ×ˢ univ)) (S.card*k) := by
  let row (x : X) (v : X × Fin e → R) := L x (fun j => v (T.perm.symm x,j))
  have hr (x : X) (hx : x ∈ S) : Feasible (row x) k :=
    (hcost x hx).input (fun j => (T.perm.symm x,j))
  obtain ⟨P,hP,hk⟩ := Feasible.stack_on (A:=fun _ : X => Fin e) S row (fun _ => k) hr
  let sel (y : X × Fin e) : Option (Σ _ : X, Fin e) :=
    if y.1 ∈ S then some ⟨y.1,y.2⟩ else none
  refine ⟨P.seq (.finish sel),?_,?_⟩
  · funext v i
    rw [Net.run_seq,Net.run,selected,B.expanded_action,PowerVec.pack,T.evaluate]
    by_cases hi : i.1 ∈ S
    · simp only [wires,sel,hi,ite_true,read_some,hP _ hi,mem_product,mem_univ,and_self]
      change L i.1 (fun j => v (T.perm.symm i.1,j)) i.2 = _
      rw [hL]
      rfl
    · simp [wires,sel,hi]
  · rw [Net.size_seq,Net.size,Nat.add_zero]
    simpa using hk

/-- The layer attached to a tensor of monomial matrices. -/
theorem monoPiece_selected {G : ℕ} {I : Fin G → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (B : PowerVec R E e) (P : ∀ i, Mono (I i) E)
    (L : Address I → (Fin e → R) → Fin e → R) (S : Finset (Address I))
    (hL : ∀ x v, L x v = B.encode ((∏ i, (P i).scale (x i)) * B.decode v))
    (hcost : ∀ x ∈ S, Feasible (L x) k) :
    Feasible (selected (B.expandMatrix (product (factors (.mono P)))) (S ×ˢ univ))
      (S.card*k) := by
  rw [show product (factors (.mono P)) = (Mono.parallel P).op from Mono.parallel_op P]
  exact monoRows_selected B (Mono.parallel P) L S hL hcost

end BSV2.Tensor.VDense
