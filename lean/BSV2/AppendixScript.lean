import BSV2.Appendix

/-!
A finite straight-line script for an arbitrary number of columns. A row
instruction is either a linear combination, a sparse tensor power, or one
axis call. The two source positions use the same optional-index convention
as BSV2.Net. Programs and their instructions do not depend on f.
-/
namespace BSV2.Appendix.Gen
open Finset Matrix
variable {K X I J O A : Type} [CommRing K] {l : ℕ} [Fintype X]

abbrev Split (X : Type) [Fintype X] (l : ℕ) := Fin (Fintype.card X/l) × ZMod l

def Keyed (D : Matrix X X K) (s : X × X → X) :=
  ∀ y x z w, D y x ≠ 0 → D z w ≠ 0 → s (y,x) = s (z,w) → y=z ∧ x=w

abbrev Sparse (K X : Type) [CommRing K] :=
  {p : Matrix X X K × (X × X → X) // Keyed p.1 p.2}

abbrev Op (K X : Type) [CommRing K] [Fintype X] (l : ℕ) :=
  (K × K) ⊕ (Sparse K X ⊕ (X ≃ Split X l))

abbrev Instr (K X : Type) [CommRing K] [Fintype X] (l : ℕ) (I : Type) :=
  Op K X l × Option I × Option I

def axis (F : Phase K l) (e : X ≃ Split X l) : Matrix X X K :=
  (cartesian (1 : Matrix (Fin (Fintype.card X/l)) _ K) (digitMatrix F)).submatrix e e

def takeRow {Y : Type} (x : I → Y → K) (i : Option I) : Y → K := i.elim 0 x

def cost (g : Instr K X l I) : ℕ :=
  match g.1 with
  | .inr (.inr _) => 1
  | _ => 0

def applyOp (F : Phase K l) (f : ℕ) (w : Op K X l)
    (x y : Columns f X → K) : Columns f X → K :=
  match w with
  | .inl p => fun j => p.1*x j + p.2*y j
  | .inr (.inl p) => (power p.val.1 f).mulVec x
  | .inr (.inr e) => (power (axis F e) f).mulVec x

def runGate (F : Phase K l) (f : ℕ) (g : Instr K X l I)
    (x : I → Columns f X → K) :=
  applyOp F f g.1 (takeRow x g.2.1) (takeRow x g.2.2)

def next (F : Phase K l) (f : ℕ) (g : Instr K X l I)
    (x : I → Columns f X → K) : Option I → Columns f X → K :=
  fun i => i.elim (runGate F f g x) x

def wire {Y : Type} (s : O → Option I) (x : I → Y → K) : O → Y → K :=
  fun o => takeRow x (s o)

def route (g : Instr K X l I) (s : I → Option J) : Instr K X l J :=
  (g.1,g.2.1.bind s,g.2.2.bind s)

omit [Fintype X] in
theorem get_bind {Y : Type} (s : I → Option J) (x : J → Y → K) (i : Option I) :
    takeRow x (i.bind s) = takeRow (wire s x) i := by cases i <;> rfl

theorem next_route (F : Phase K l) (f : ℕ) (g : Instr K X l I) (s : I → Option J)
    (x : J → Columns f X → K) :
    wire (liftWires s) (next F f (route g s) x) = next F f g (wire s x) := by
  funext i
  cases i with
  | none =>
    change runGate F f (route g s) x = runGate F f g (wire s x)
    simp only [runGate,route,get_bind]
  | some i =>
    change takeRow _ ((s i).map some) = takeRow x (s i)
    cases s i <;> rfl

inductive Script (K X : Type) [CommRing K] [Fintype X] (l : ℕ) : Type → Type → Type 1 where
  | done {I O : Type} (s : O → Option I) : Script K X l I O
  | put {I O : Type} (g : Instr K X l I) (p : Script K X l (Option I) O) : Script K X l I O

namespace Script

def run (F : Phase K l) (f : ℕ) {I : Type} :
    Script K X l I O → (I → Columns f X → K) → O → Columns f X → K
  | .done s, x => wire s x
  | .put g p, x => p.run F f (next F f g x)

def calls {I : Type} : Script K X l I O → ℕ
  | .done _ => 0
  | .put g p => cost g + p.calls

def size {I : Type} : Script K X l I O → ℕ
  | .done _ => 0
  | .put _ p => p.size+1

def pre {I J : Type} (P : Script K X l I O) (s : I → Option J) : Script K X l J O :=
  match P with
  | .done r => .done (fun o => (r o).bind s)
  | .put g p => .put (route g s) (p.pre (liftWires s))

theorem run_pre (P : Script K X l I O) (s : I → Option J)
    (F : Phase K l) (f : ℕ) (x : J → Columns f X → K) :
    (P.pre s).run F f x = P.run F f (wire s x) := by
  induction P generalizing J with
  | done r => exact funext fun o => get_bind s x (r o)
  | put g p ih => rw [pre,run,run,ih,next_route]

@[simp] theorem calls_pre (P : Script K X l I O) (s : I → Option J) :
    (P.pre s).calls = P.calls := by
  induction P generalizing J with
  | done => rfl
  | put g p ih => rw [pre,calls,calls,ih]; rfl

def post {I : Type} (P : Script K X l I O) (s : A → O) : Script K X l I A :=
  match P with
  | .done r => .done (r ∘ s)
  | .put g p => .put g (p.post s)

theorem run_post (P : Script K X l I O) (s : A → O)
    (F : Phase K l) (f : ℕ) (x : I → Columns f X → K) :
    (P.post s).run F f x = (P.run F f x) ∘ s := by
  induction P with
  | done => rfl
  | put g p ih => rw [post,run,run,ih]

@[simp] theorem calls_post (P : Script K X l I O) (s : A → O) :
    (P.post s).calls = P.calls := by
  induction P with
  | done => rfl
  | put g p ih => rw [post,calls,calls,ih]

def seq {I : Type} (P : Script K X l I J) (Q : Script K X l J O) : Script K X l I O :=
  match P with
  | .done r => Q.pre r
  | .put g p => .put g (p.seq Q)

theorem run_seq (P : Script K X l I J) (Q : Script K X l J O)
    (F : Phase K l) (f : ℕ) (x : I → Columns f X → K) :
    (P.seq Q).run F f x = Q.run F f (P.run F f x) := by
  induction P with
  | done r => exact Q.run_pre r F f x
  | put g p ih => rw [seq,run,run,ih]

@[simp] theorem calls_seq (P : Script K X l I J) (Q : Script K X l J O) :
    (P.seq Q).calls = P.calls+Q.calls := by
  induction P with
  | done => simp [seq,calls]
  | put g p ih => rw [seq,calls,calls,ih,add_assoc]

def retain {I : Type} (P : Script K X l I O) (s : J → Option I) : Script K X l I (J ⊕ O) :=
  match P with
  | .done r => .done (Sum.elim s r)
  | .put g p => .put g (p.retain (fun j => (s j).map some))

theorem run_retain (P : Script K X l I O) (s : J → Option I)
    (F : Phase K l) (f : ℕ) (x : I → Columns f X → K) :
    (P.retain s).run F f x = Sum.elim (wire s x) (P.run F f x) := by
  induction P with
  | done => funext i; cases i <;> rfl
  | put g p ih =>
    rw [retain,run,run,ih]
    funext i
    cases i with
    | inr => rfl
    | inl j =>
      change takeRow _ ((s j).map some) = takeRow x (s j)
      cases s j <;> rfl

@[simp] theorem calls_retain (P : Script K X l I O) (s : J → Option I) :
    (P.retain s).calls = P.calls := by
  induction P with
  | done => rfl
  | put g p ih => rw [retain,calls,calls,ih]

def fork (P : Script K X l I O) (Q : Script K X l I J) : Script K X l I (O ⊕ J) :=
  (P.retain some).seq ((Q.pre (some ∘ Sum.inl)).retain (some ∘ Sum.inr))

theorem run_fork (P : Script K X l I O) (Q : Script K X l I J)
    (F : Phase K l) (f : ℕ) (x : I → Columns f X → K) :
    (P.fork Q).run F f x = Sum.elim (P.run F f x) (Q.run F f x) := by
  rw [fork,run_seq,run_retain,run_retain,run_pre]
  rfl

@[simp] theorem calls_fork (P : Script K X l I O) (Q : Script K X l I J) :
    (P.fork Q).calls = P.calls+Q.calls := by simp [fork]

end Script
end BSV2.Appendix.Gen
