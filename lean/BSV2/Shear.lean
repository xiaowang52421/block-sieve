import BSV2.CubeOrder

namespace BSV2.Tensor
open SparseCount Finset Row Coding
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
  {G e : ℕ} {I : Fin G → Type} {u : ℕ → ℕ}

/-- Exactly the gate part of the shear assumption; construction time is separate. -/
def HasShear (R : Type) [CommRing R] (G : ℕ) (u : ℕ → ℕ) :=
  ∀ j ≤ G, Feasible (R:=R) (shearPower j) (u j)

def onCube (P : Pairs I) (z : Tags P) (v : Bits P z → R) (y : Bits P z) :=
  ∑ x : Bits P z, if ∀ i, y i ≤ x i then v x else 0

theorem onCube_feasible (hu : HasShear R G u) (P : Pairs I) (z : Tags P) :
    Feasible (R:=R) (onCube P z) (u (dim P z)) := by
  have hd : dim P z ≤ G := by
    have h := dim_le (P:=P) (J:=univ) (by simp [confined]) z
    simpa using h
  have h := ((hu _ hd).input (cubeEquiv P z).symm).post (cubeEquiv P z)
  apply h.congr
  intro v y
  rw [shearPower, ← Equiv.sum_comp (cubeEquiv P z)]
  refine sum_congr rfl fun x _ => ?_
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  have he : (∀ i, cubeEquiv P z y i ≤ cubeEquiv P z x i) ↔ ∀ i, y i ≤ x i :=
    (coord_order P z x y).symm
  simp only [he]

def cubeBlock (P : Pairs I) (z : Tags P) (x : Cell I e → R) (i : Fin e × Bits P z) :=
  onCube P z (fun y => x (decode P z y, i.1)) i.2

theorem cubeBlock_feasible (hu : HasShear R G u) (P : Pairs I) (z : Tags P) :
    Feasible (R:=R) (cubeBlock (e:=e) P z) (e*u (dim P z)) := by
  have ht := (onCube_feasible hu P z).replicate (J:=Fin e)
  rw [Fintype.card_fin] at ht
  exact ht.input (fun i => (decode P z i.2,i.1))

variable [∀ i,Fintype (I i)] [∀ i,DecidableEq (I i)]

theorem union_of_cubes (hu : HasShear R G u) (B : PowerVec R E e) (P : Pairs I)
    {S : Finset (Address I)} (hs : stable P S) :
    Feasible (selected (B.expandMatrix (product (pairFamily P))) (strip e S))
      (e * ∑ z ∈ kept P S, u (dim P z)) := by
  obtain ⟨Q,hQ,hq⟩ := Feasible.stack_on (A:=fun z => Fin e × Bits P z)
    (kept P S) (cubeBlock (e:=e) (R:=R) P) (fun z => e*u (dim P z)) (fun z _ => cubeBlock_feasible hu P z)
  let sel (y : Cell I e) : Option (Σ z, Fin e × Bits P z) :=
    if y.1 ∈ S then some ⟨(cubes P y.1).1,y.2,(cubes P y.1).2⟩ else none
  refine ⟨Q.seq (.finish sel),?_,?_⟩
  · funext v i
    rw [Net.run_seq,Net.run]
    obtain ⟨y,j⟩ := i
    obtain ⟨⟨z,a⟩,rfl⟩ := (cubes P).symm.surjective y
    by_cases h : decode P z a ∈ S
    · have hm := (keep_iff z).mpr ((hs z a (origin P z)).mp h)
      rw [selected,ite_eq_left (strip_mem.mpr h)]
      refine Eq.trans ?_ (cube_expanded P z B v a j).symm
      change wires sel _ (decode P z a,j) = _
      have he : sel (decode P z a,j) = some ⟨z,j,a⟩ := by
        have hq' : cubes P (decode P z a) = ⟨z,a⟩ := (cubes P).apply_symm_apply _
        unfold sel
        simp only [h,ite_true]
        exact congrArg (fun z' : Σ z, Bits P z =>
          (some ⟨z'.1,j,z'.2⟩ : Option (Σ z, Fin e × Bits P z))) hq'
      rw [wires,he,read_some,hQ _ hm]
      rfl
    · rw [selected,ite_eq_right (mt strip_mem.mp h)]
      change wires sel _ (decode P z a,j) = _
      simp [wires,sel,h]
  · rw [Net.size_seq,Net.size,Nat.add_zero,mul_sum]
    exact hq

theorem shear_stage (hu : HasShear R G u) (B : PowerVec R E e) (P : Pairs I)
    {J : Finset (Fin G)} {S : Finset (Address I)} (hs : Whole J S) :
    Feasible (selected (B.expandMatrix (partialOp (pairFamily P) J)) (strip e S))
      (shearWork e u P J S) := by
  rw [partial_pair]
  exact union_of_cubes hu B _ (hs.stable (restrict_confined _ _))

end BSV2.Tensor

