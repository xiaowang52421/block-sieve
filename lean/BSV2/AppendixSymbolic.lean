import BSV2.AppendixPatterns

/-!
Symbolic evaluation of a finite script. Tests use a functional on a
single-column matrix; a tensor-power instruction precomposes that
functional with ordinary matrix multiplication. The invariant allows an
arbitrary subsequent matrix, so composition never discards a cross term.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K X I O J : Type} [CommRing K] [Fintype X] {l f : ℕ}

abbrev Response (K X J : Type) := J → Probe K X → K

def prependMatrix (D : Matrix X X K) (s : Response K X J) : Response K X J :=
  fun i q => s i (fun A => q (D*A))

def symbolicOp (F : Phase K l) (w : Op K X l) (a b : Response K X J) : Response K X J :=
  match w with
  | .inl p => fun i q => p.1*a i q + p.2*b i q
  | .inr (.inl p) => prependMatrix p.val.1 a
  | .inr (.inr e) => prependMatrix (axis F e) a

def getResponse (s : I → Response K X J) (i : Option I) : Response K X J := i.elim 0 s

def symbolicGate (F : Phase K l) (g : Instr K X l I) (s : I → Response K X J) :=
  symbolicOp F g.1 (getResponse s g.2.1) (getResponse s g.2.2)

def symbolicNext (F : Phase K l) (g : Instr K X l I) (s : I → Response K X J) :
    Option I → Response K X J := fun i => i.elim (symbolicGate F g s) s

def Script.symbolic (F : Phase K l) {I : Type} :
    Script K X l I O → (I → Response K X J) → O → Response K X J
  | .done s, p => fun o => getResponse p (s o)
  | .put g P, p => P.symbolic F (symbolicNext F g p)

variable [Fintype J]

def Models (x : RowsAt K X J f) (a : Response K X J) (u : Columns f X → K) :=
  ∀ (D : Matrix X X K) (y : Columns f X),
    (power D f).mulVec u y = ∑ i, ∑ z, a i (fun A => power (D*A) f y z)*x i z

namespace Models
variable {x : RowsAt K X J f} {s : I → Response K X J} {u : RowsAt K X I f}
  {a b : Response K X J} {v w : Columns f X → K}

theorem zero (x : RowsAt K X J f) : Models x 0 0 := by
  intro D y
  simp

theorem take (h : ∀ i, Models x (s i) (u i)) (j : Option I) :
    Models x (getResponse s j) (takeRow u j) := by
  cases j with
  | none => exact zero x
  | some i => exact h i

theorem prepend (h : Models x a v) (A : Matrix X X K) :
    Models x (prependMatrix A a) ((power A f).mulVec v) := by
  intro D y
  rw [mulVec_mulVec,← power_mul,h]
  simp only [prependMatrix,Matrix.mul_assoc]

theorem combine (h : Models x a v) (g : Models x b w) (r t : K) :
    Models x (fun i q => r*a i q+t*b i q) (fun z => r*v z+t*w z) := by
  intro D y
  change (power D f).mulVec (r • v+t • w) y = _
  rw [mulVec_add,mulVec_smul,mulVec_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,h,g]
  simp only [smul_eq_mul,mul_sum,add_mul,sum_add_distrib,mul_assoc]

theorem gate (h : ∀ i, Models x (s i) (u i)) (F : Phase K l) (g : Instr K X l I) :
    Models x (symbolicGate F g s) (runGate F f g u) := by
  rcases g with ⟨(q|(p|e)),i,j⟩
  · exact (take h i).combine (take h j) q.1 q.2
  · exact (take h i).prepend p.val.1
  · exact (take h i).prepend (axis F e)

theorem step (h : ∀ i, Models x (s i) (u i)) (F : Phase K l)
    (g : Instr K X l I) (i : Option I) :
    Models x (symbolicNext F g s i) (next F f g u i) := by
  cases i with
  | none => exact gate h F g
  | some j => exact h j

theorem run (h : ∀ i, Models x (s i) (u i)) (F : Phase K l) (P : Script K X l I O) (o : O) :
    Models x (P.symbolic F s o) (P.run F f u o) := by
  induction P with
  | done d => exact take h (d o)
  | put g P ih => exact ih (step h F g) o

theorem entry [DecidableEq X] (h : Models x a v) (y : Columns f X) :
    v y = ∑ i, ∑ z, a i (observe K y z)*x i z := by
  have he := h 1 y
  simp only [power_one,Matrix.one_mul,Matrix.one_mulVec] at he
  exact he

end Models

variable [DecidableEq X] [DecidableEq J]

def identityRows (K X : Type) [CommRing K] [DecidableEq X] : J → Response K X J :=
  fun j i q => if i=j then q 1 else 0

theorem identity_models (x : RowsAt K X J f) (j : J) :
    Models x (identityRows K X j) (x j) := by
  intro D y
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp only [identityRows,ite_true,Matrix.mul_one]
    rfl
  · intro i _ hi
    simp [identityRows,hi]

def Script.coeff (F : Phase K l) (P : Script K X l J O) : O → Response K X J :=
  P.symbolic F (identityRows K X)

theorem Script.expansion (F : Phase K l) (P : Script K X l J O)
    (x : RowsAt K X J f) (o : O) (y : Columns f X) :
    P.run F f x o y = ∑ i, ∑ z, P.coeff F o i (observe K y z)*x i z :=
  (Models.run (identity_models x) F P o).entry y

end BSV2.Appendix.Gen
