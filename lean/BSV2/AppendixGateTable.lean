import BSV2.AppendixSparseTable

/-! Scalar expansion of the three row instructions. A linear combination
and a sparse power each occupy one row-volume of gates. An axis instruction
copies the stored recursive gate table into disjoint passive fibres. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K I O X : Type} [CommRing K] {l f v n : ℕ}

def layer (s : O ≃ Fin n) (g : O → Gate K I) : DAG K I O :=
  ⟨n,fun z => (g (s.symm z)).route (some ∘ Sum.inl),fun y => some (.inr (s y).val)⟩

theorem layer_good (s : O ≃ Fin n) (g : O → Gate K I) :
    (layer s g).Good (fun x y => (g y).run x) := by
  have hs (r : Option I) (j : ℕ) : Before j (r.bind (some ∘ Sum.inl)) := by
    intro k
    cases r <;> simp
  refine ⟨⟨fun _ => ⟨hs _ _,hs _ _⟩,?_⟩,fun x => ?_⟩
  · intro y i h
    have he : (s y).val = i := Sum.inr.inj (Option.some.inj h)
    exact he ▸ (s y).isLt
  let w := fun z => if h : z<n then (g (s.symm ⟨z,h⟩)).run x else 0
  refine ⟨w,fun i => ?_,fun y => ?_⟩
  · change Fin n at i
    simp only [layer,Gate.run_route,w,dite_eq_left i.isLt,Fin.eta]
    rfl
  · change w (s y).val = _
    rw [show w (s y).val = (g (s.symm (s y))).run x from dite_eq_left (s y).isLt,
      Equiv.symm_apply_apply]

def getWire (i : Option I) (a : X) := i.map (fun j => (j,a))

theorem getWire_eq {f : ℕ} (x : I × Columns f X → K) (i : Option I) (a : Columns f X) :
    read x (getWire i a) = takeRow (row x) i a := by cases i <;> rfl

variable [NeZero l] [Fintype X] [DecidableEq X] [DecidableEq K]

def axisOrder (e : X ≃ Split X l) (f : ℕ) :
    Columns f X ≃ Columns f (Fin (Fintype.card X/l)) × Plane l f :=
  (columnsEquiv e f).trans (colPair ..)

def axisDAG (e : X ≃ Split X l) (P : DAG K (Plane l f) (Plane l f)) :
    DAG K (Columns f X) (Columns f X) :=
  ((P.tile (wordCode (Equiv.refl (Fin (Fintype.card X/l))) f)).pre
    (some ∘ (axisOrder e f).symm)).post (axisOrder e f)

omit [DecidableEq K] [DecidableEq X] in
theorem axis_good (F : Phase K l) (e : X ≃ Split X l)
    {P : DAG K (Plane l f) (Plane l f)} (h : P.Good (dft F)) :
    (axisDAG e P).Good (power (axis F e) f).mulVec := by
  have he := h.tile (wordCode (Equiv.refl (Fin (Fintype.card X/l))) f)
  refine ((he.input (axisOrder e f).symm).post (axisOrder e f)).congr ?_
  intro x y
  rw [axis,power_submatrix,power_cartesian,power_one] 
  rw [submatrix_mulVec_equiv,Function.comp_apply,submatrix_mulVec_equiv,
    Function.comp_apply,cartesian_identity,digitMatrix_run]
  rfl

def expandGate (s : X ≃ Fin v) (P : DAG K (Plane l f) (Plane l f))
    (g : Instr K X l I) : DAG K (Batch I X f) (Columns f X) :=
  match g.1 with
  | .inl z => layer (wordCode s f)
      (fun x => ⟨z.1,getWire g.2.1 x,z.2,getWire g.2.2 x⟩)
  | .inr (.inl p) => (sparseDAG s p f).pre (getWire g.2.1)
  | .inr (.inr e) => (axisDAG e P).pre (getWire g.2.1)

theorem expand_good (F : Phase K l) (s : X ≃ Fin v)
    {P : DAG K (Plane l f) (Plane l f)} (h : P.Good (dft F)) (g : Instr K X l I) :
    (expandGate s P g).Good (fun x => runGate F f g (row x)) := by
  rcases g with ⟨(z|(p|e)),i,j⟩
  · refine (layer_good (wordCode s f)
      (fun x => ⟨z.1,getWire i x,z.2,getWire j x⟩)).congr ?_
    intro x y
    simp only [Gate.run,getWire_eq]
    rfl
  · exact ((sparse_good s p f).pre (getWire i)).congr fun x y =>
      congrFun (congrArg (power p.val.1 f).mulVec (funext (getWire_eq x i))) y
  · exact ((axis_good F e h).pre (getWire i)).congr fun x y =>
      congrFun (congrArg (power (axis F e) f).mulVec (funext (getWire_eq x i))) y

omit [NeZero l] in
theorem expand_count (s : X ≃ Fin (Fintype.card X)) (P : DAG K (Plane l f) (Plane l f))
    (g : Instr K X l I) :
    (expandGate s P g).count ≤ cost g*((Fintype.card X/l)^f)*P.count + (Fintype.card X)^f := by
  rcases g with ⟨(z|(p|e)),i,j⟩
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_left _ _
  · change _ ≤ 1*_ * _ + _
    rw [one_mul]
    exact Nat.le_add_right _ _

end BSV2.Appendix.Gen
