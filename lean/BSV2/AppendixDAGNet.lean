import BSV2.AppendixDAGTile

/-!
Recorded gate addresses refine the same binary gate semantics used in the
rest of the paper. This conversion is for the correctness proof. The direct
gate table does not have to be converted to de Bruijn indices to run.
-/
namespace BSV2.Appendix.Gen.DAG
variable {K I O J : Type} [CommRing K] {d n : ℕ}

def extendMap (d : ℕ) (s : I ⊕ ℕ → Option J) : I ⊕ ℕ → Option (Option J) :=
  Sum.elim (fun i => (s (.inl i)).map some)
    (fun i => if i=d then some none else (s (.inr i)).map some)

def buildNet (P : DAG K I O) (n d : ℕ) (h : d+n=P.count) {J : Type}
    (s : I ⊕ ℕ → Option J) : Net K J O :=
  match n with
  | 0 => .finish (fun o => (P.output o).bind s)
  | n+1 =>
    .gate ((P.gate ⟨d,by omega⟩).route s)
      (buildNet P n (d+1) (by omega) (extendMap d s))

def initial : I ⊕ ℕ → Option I := Sum.elim some (fun _ => none)

def toNet (P : DAG K I O) : Net K I O := buildNet P P.count 0 (Nat.zero_add _) initial

omit [CommRing K] in
theorem buildNet_count (P : DAG K I O) (h : d+n=P.count) (s : I ⊕ ℕ → Option J) :
    (buildNet P n d h s).size = n := by
  induction n generalizing d J with
  | zero => rfl
  | succ n ih => rw [buildNet,Net.size,ih]

omit [CommRing K] in
theorem size_toNet (P : DAG K I O) : P.toNet.size = P.count := buildNet_count .. 

def Knows (d : ℕ) (s : I ⊕ ℕ → Option J) (x : I → K) (w : ℕ → K) (y : J → K) :=
  ∀ r : Ref I, Before d r → read y (r.bind s) = read (Sum.elim x w) r

theorem knows_gate {s : I ⊕ ℕ → Option J} {x : I → K} {w : ℕ → K} {y : J → K}
    (h : Knows d s x w y) {g : Gate K (I ⊕ ℕ)} (hg : Within d g) :
    (g.route s).run y = g.run (Sum.elim x w) := by
  simp only [Gate.run,Gate.route,h _ hg.1,h _ hg.2]

theorem knows_next {s : I ⊕ ℕ → Option J} {x : I → K} {w : ℕ → K} {y : J → K}
    (h : Knows d s x w y) {g : Gate K (I ⊕ ℕ)} (hg : Within d g)
    (he : g.run (Sum.elim x w)=w d) :
    Knows (d+1) (extendMap d s) x w ((g.route s).next y) := by
  rintro (_|(i|j)) hr
  · rfl
  · have hi := h (some (.inl i)) (by intro z;simp)
    simp only [Option.bind_some,extendMap,Sum.elim_inl] at hi ⊢
    cases h' : s (.inl i) <;> rw [h'] at hi <;> exact hi
  · have hj := hr j rfl
    by_cases h' : j=d
    · subst j
      simp only [Option.bind_some,extendMap,Sum.elim_inr,ite_true,read_some,Gate.next_gate]
      exact (knows_gate h hg).trans he
    · have hi := h (some (.inr j)) (by intro z hz; cases hz;omega)
      simp only [Option.bind_some,extendMap,Sum.elim_inr,ite_eq_right h'] at hi ⊢
      cases e : s (.inr j) <;> rw [e] at hi <;> exact hi

theorem buildNet_run {P : DAG K I O} (hP : P.Safe) (x : I → K) (w : ℕ → K)
    (hg : ∀ i, (P.gate i).run (Sum.elim x w)=w i.val)
    (h : d+n=P.count) (s : I ⊕ ℕ → Option J) (y : J → K) (hs : Knows d s x w y) (o : O) :
    (buildNet P n d h s).run y o = read (Sum.elim x w) (P.output o) := by
  induction n generalizing d J with
  | zero =>
    rw [Nat.add_zero] at h
    subst d
    exact hs _ (hP.2 o)
  | succ n ih =>
    rw [buildNet,Net.run]
    exact ih _ _ _ (knows_next hs (hP.1 ⟨d,by omega⟩) (hg _))

theorem Good.run {P : DAG K I O} {f : (I → K) → O → K}
    (h : P.Good f) : P.toNet.run = f := by
  funext x o
  obtain ⟨w,hg,ho⟩ := h.2 x
  rw [← ho]
  refine buildNet_run h.1 x w hg _ initial x ?_ o
  rintro (_|(_|j)) hr
  · rfl
  · rfl
  · exact (Nat.not_lt_zero j (hr j rfl)).elim

theorem Good.feasible {P : DAG K I O} {f : (I → K) → O → K}
    (h : P.Good f) : Feasible f P.count :=
  ⟨P.toNet,h.run,P.size_toNet.le⟩

end BSV2.Appendix.Gen.DAG
