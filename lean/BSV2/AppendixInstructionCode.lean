import BSV2.AppendixFiniteTests

/-! Positional encoding of a single row instruction. Both maps of a
permutation are supplied and checked. A sparse instruction includes
an injective support key and is checked on every pair of entries. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K X Y I : Type} [CommRing K] [Fintype X] {l q i v u : ℕ}

def planeOrder (l A : ℕ) [NeZero l] : Plane l A ≃ Fin (l^A) :=
  ((Equiv.refl _).arrowCongr (digitEquiv l).symm).trans finFunctionFinEquiv

def prodCode (x : X ≃ Fin v) (y : Y ≃ Fin u) : X × Y ≃ Fin (v*u) :=
  (x.prodCongr y).trans finProdFinEquiv

def sumCode (x : X ≃ Fin v) (y : Y ≃ Fin u) : X ⊕ Y ≃ Fin (v+u) :=
  (x.sumCongr y).trans finSumFinEquiv

def funCode (x : X ≃ Fin v) (y : Y ≃ Fin u) : (X → Y) ≃ Fin (u^v) :=
  (x.arrowCongr y).trans finFunctionFinEquiv

def optCode (s : I ≃ Fin i) : Option I ≃ Fin (i+1) :=
  s.optionCongr.trans (finSuccEquiv i).symm

abbrev Draft (K X : Type) [Fintype X] (l : ℕ) :=
  (K × K) ⊕ ((Matrix X X K × (X × X → X)) ⊕ ((X → Split X l) × (Split X l → X)))

def rawCount (q v u : ℕ) := q*q + ((q^v)^v*v^(v*v) + u^v*v^u)

def opCount (q v l : ℕ) := rawCount q v (v/l*l)

def rawCode [NeZero l] (r : K ≃ Fin q) (x : X ≃ Fin (Fintype.card X)) :
    Draft K X l ≃ Fin (opCount q (Fintype.card X) l) :=
  let h := prodCode (Equiv.refl (Fin (Fintype.card X/l))) (digitEquiv l).symm
  sumCode (prodCode r r)
    (sumCode (prodCode (Matrix.of.symm.trans (funCode x (funCode x r))) (funCode (prodCode x x) x))
      (prodCode (funCode x h) (funCode h x)))

def eraseOp : Op K X l → Draft K X l
  | .inl z => .inl z
  | .inr (.inl p) => .inr (.inl p.val)
  | .inr (.inr e) => .inr (.inr (e,e.symm))

variable [DecidableEq K] [DecidableEq X] [NeZero l]

instance (D : Matrix X X K) (h : X × X → X) : Decidable (Keyed D h) := by
  unfold Keyed
  refine @Fintype.decidableForallFintype X _ (fun y => ?_) _
  refine @Fintype.decidableForallFintype X _ (fun x => ?_) _
  refine @Fintype.decidableForallFintype X _ (fun z => ?_) _
  refine @Fintype.decidableForallFintype X _ (fun w => ?_) _
  infer_instance

def parseOp : Draft K X l → Option (Op K X l)
  | .inl z => some (.inl z)
  | .inr (.inl p) => if h : Keyed p.1 p.2 then some (.inr (.inl ⟨p,h⟩)) else none
  | .inr (.inr (s,t)) =>
    if h : (∀ y, t (s y)=y) ∧ (∀ z, s (t z)=z) then
      some (.inr (.inr ⟨s,t,h.1,h.2⟩)) else none

theorem parse_erase (w : Op K X l) : parseOp (eraseOp w) = some w := by
  rcases w with z|⟨p⟩|e
  · rfl
  · rw [eraseOp,parseOp,dite_eq_left p.property]
  · simp only [eraseOp,parseOp,Equiv.symm_apply_apply,Equiv.apply_symm_apply,
      implies_true,and_self,dite_true]
    rfl

def instrCount (q v l i : ℕ) := opCount q v l*((i+1)*(i+1))

def operandsCode (l : ℕ) [NeZero l] (r : K ≃ Fin q) (x : X ≃ Fin (Fintype.card X)) (s : I ≃ Fin i) :
    Draft K X l × Option I × Option I ≃ Fin (instrCount q (Fintype.card X) l i) :=
  prodCode (rawCode r x) (prodCode (optCode s) (optCode s))

def parseGate (l : ℕ) [NeZero l] (r : K ≃ Fin q) (x : X ≃ Fin (Fintype.card X)) (s : I ≃ Fin i)
    (k : Fin (instrCount q (Fintype.card X) l i)) : Option (Instr K X l I) :=
  let p := (operandsCode l r x s).symm k
  (parseOp p.1).map (fun w => (w,p.2))

theorem gate_encoded (r : K ≃ Fin q) (x : X ≃ Fin (Fintype.card X)) (s : I ≃ Fin i)
    (g : Instr K X l I) : ∃ k, parseGate l r x s k = some g := by
  refine ⟨operandsCode l r x s (eraseOp g.1,g.2),?_⟩
  simp only [parseGate,Equiv.symm_apply_apply,parse_erase,Option.map_some]

end BSV2.Appendix.Gen
