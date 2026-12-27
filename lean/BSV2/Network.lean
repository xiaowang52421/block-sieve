import BSV2.Mass

/-!
Binary linear straight-line programs, with named sources and explicit wiring.
Each gate has two (possibly zero) predecessors and computes a weighted sum.
A result wire may be reused at arbitrarily many later gates or outputs.
-/
namespace BSV2
variable {R I J K O A : Type} [CommRing R]

def read (x : I → R) : Option I → R := fun i => Option.elim i 0 x

@[simp] theorem read_zero (x : I → R) : read x none = 0 := rfl
@[simp] theorem read_some (x : I → R) (i : I) : read x (some i) = x i := rfl

structure Gate (R I : Type) where
  a : R
  left : Option I
  b : R
  right : Option I

def Gate.run (g : Gate R I) (x : I → R) := g.a * read x g.left + g.b * read x g.right

def Gate.route (g : Gate R I) (s : I → Option J) : Gate R J :=
  ⟨g.a, g.left.bind s, g.b, g.right.bind s⟩

def Gate.next (g : Gate R I) (x : I → R) : Option I → R :=
  fun i => Option.elim i (g.run x) x

@[simp] theorem Gate.next_gate (g : Gate R I) (x : I → R) : g.next x none = g.run x := rfl
@[simp] theorem Gate.next_keep (g : Gate R I) (x : I → R) (i : I) : g.next x (some i) = x i := rfl

def wires (s : I → Option J) (x : J → R) : I → R := fun i => read x (s i)

theorem read_bind (s : I → Option J) (x : J → R) (i : Option I) :
    read x (i.bind s) = read (wires s x) i := by cases i <;> rfl

theorem Gate.run_route (g : Gate R I) (s : I → Option J) (x : J → R) :
    (g.route s).run x = g.run (wires s x) := by
  simp only [Gate.route,Gate.run,read_bind]

def liftWires (s : I → Option J) : Option I → Option (Option J)
  | none => some none
  | some i => (s i).map some

theorem Gate.next_route (g : Gate R I) (s : I → Option J) (x : J → R) :
    wires (liftWires s) ((g.route s).next x) = g.next (wires s x) := by
  funext i
  cases i with
  | none => exact g.run_route s x
  | some i =>
    simp only [wires,liftWires,Gate.next_keep]
    cases s i <;> rfl

inductive Net (R : Type) : Type → Type → Type 1 where
  | finish {I O : Type} (s : O → Option I) : Net R I O
  | gate {I O : Type} (g : Gate R I) (tail : Net R (Option I) O) : Net R I O

namespace Net

def size {I : Type} : Net R I O → ℕ
  | .finish _ => 0
  | .gate _ p => p.size + 1

def run {I : Type} : Net R I O → (I → R) → O → R
  | .finish s, x => wires s x
  | .gate g p, x => p.run (g.next x)

def pre {I J : Type} (P : Net R I O) (s : I → Option J) : Net R J O :=
  match P with
  | .finish f => .finish (fun o => (f o).bind s)
  | .gate g p => .gate (g.route s) (p.pre (liftWires s))

theorem run_pre (P : Net R I O) (s : I → Option J) (x : J → R) :
    (P.pre s).run x = P.run (wires s x) := by
  induction P generalizing J with
  | finish f => exact funext (fun o => read_bind s x (f o))
  | gate g p ih => rw [pre,run,run,ih,Gate.next_route]

omit [CommRing R] in
@[simp] theorem size_pre (P : Net R I O) (s : I → Option J) :
    (P.pre s).size = P.size := by
  induction P generalizing J with
  | finish => rfl
  | gate g p ih => rw [pre,size,size,ih]

def post {I : Type} (P : Net R I O) (s : A → O) : Net R I A :=
  match P with
  | .finish f => .finish (f ∘ s)
  | .gate g p => .gate g (p.post s)

theorem run_post (P : Net R I O) (s : A → O) (x : I → R) :
    (P.post s).run x = P.run x ∘ s := by
  induction P with
  | finish => rfl
  | gate g p ih => rw [post,run,run,ih]

omit [CommRing R] in
@[simp] theorem size_post (P : Net R I O) (s : A → O) :
    (P.post s).size = P.size := by
  induction P with
  | finish => rfl
  | gate g p ih => rw [post,size,size,ih]

def seq {I : Type} (P : Net R I J) (Q : Net R J O) : Net R I O :=
  match P with
  | .finish s => Q.pre s
  | .gate g p => .gate g (p.seq Q)

theorem run_seq (P : Net R I J) (Q : Net R J O) (x : I → R) :
    (P.seq Q).run x = Q.run (P.run x) := by
  induction P with
  | finish s => exact Q.run_pre s x
  | gate g p ih => rw [seq,run,run,ih]

omit [CommRing R] in
@[simp] theorem size_seq (P : Net R I J) (Q : Net R J O) :
    (P.seq Q).size = P.size + Q.size := by
  induction P with
  | finish => simp [seq,size]
  | gate g p ih => rw [seq,size,size,ih]; omega

/-- Pass selected inputs to the output without inserting copy gates. -/
def retain {I : Type} (P : Net R I O) (s : A → Option I) : Net R I (A ⊕ O) :=
  match P with
  | .finish f => .finish (Sum.elim s f)
  | .gate g p => .gate g (p.retain (fun a => (s a).map some))

theorem run_retain (P : Net R I O) (s : A → Option I) (x : I → R) :
    (P.retain s).run x = Sum.elim (wires s x) (P.run x) := by
  induction P with
  | finish =>
    funext i
    cases i <;> rfl
  | gate g p ih =>
    rw [retain,run,ih,run]
    funext i
    cases i with
    | inr => rfl
    | inl a =>
      simp only [Sum.elim_inl, wires]
      cases s a <;> rfl

omit [CommRing R] in
@[simp] theorem size_retain (P : Net R I O) (s : A → Option I) :
    (P.retain s).size = P.size := by
  induction P with
  | finish => rfl
  | gate g p ih => rw [retain,size,size,ih]

def fork (P : Net R I J) (Q : Net R I O) : Net R I (J ⊕ O) :=
  (P.retain some).seq ((Q.pre (some ∘ Sum.inl)).retain (some ∘ Sum.inr))

theorem run_fork (P : Net R I J) (Q : Net R I O) (x : I → R) :
    (P.fork Q).run x = Sum.elim (P.run x) (Q.run x) := by
  rw [fork,run_seq,run_retain,run_retain,run_pre]
  rfl

omit [CommRing R] in
@[simp] theorem size_fork (P : Net R I J) (Q : Net R I O) :
    (P.fork Q).size = P.size + Q.size := by simp [fork]

end Net

end BSV2

