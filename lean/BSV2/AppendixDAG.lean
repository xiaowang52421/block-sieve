import BSV2.AppendixFiniteScript

/-!
An indexed gate table with a natural-number address for every intermediate
result. The i-th instruction may read inputs, zero or earlier instructions.
This table is independent of an input vector. Equivalence with Net is proved
separately, so output and gate addresses can be generated directly.
-/
namespace BSV2.Appendix.Gen
variable {K I O J A : Type} [CommRing K] {n m : ℕ}

abbrev Ref (I : Type) := Option (I ⊕ ℕ)

def Before (n : ℕ) (r : Ref I) : Prop :=
  ∀ j, r = some (.inr j) → j<n

def Within (n : ℕ) (g : Gate K (I ⊕ ℕ)) := Before n g.left ∧ Before n g.right

structure DAG (K I O : Type) where
  count : ℕ
  gate : Fin count → Gate K (I ⊕ ℕ)
  output : O → Ref I

namespace DAG

def Safe (P : DAG K I O) :=
  (∀ i, Within i.val (P.gate i)) ∧ ∀ o, Before P.count (P.output o)

def Good (P : DAG K I O) (f : (I → K) → O → K) :=
  P.Safe ∧ ∀ x, ∃ w : ℕ → K,
    (∀ i, (P.gate i).run (Sum.elim x w) = w i.val) ∧
      ∀ o, read (Sum.elim x w) (P.output o) = f x o

variable {P : DAG K I O} {f : (I → K) → O → K}

theorem Good.congr (h : Good P f) {f' : (I → K) → O → K}
    (he : ∀ x o, f x o=f' x o) : Good P f' :=
  (show f=f' by funext x o;exact he x o) ▸ h

def wire (s : O → Option I) : DAG K I O :=
  ⟨0,Fin.elim0,fun o => (s o).map Sum.inl⟩

theorem wire_good (s : O → Option I) : Good (K:=K) (wire s) (wires s) := by
  refine ⟨⟨fun i => Fin.elim0 i,?_⟩,fun x => ⟨0,fun i => Fin.elim0 i,?_⟩⟩
  · intro o j
    simp [wire]
  · intro o
    simp only [wire,wires]
    cases s o <;> rfl

def post (P : DAG K I O) (s : J → O) : DAG K I J :=
  ⟨P.count,P.gate,P.output ∘ s⟩

theorem Good.post (h : Good P f) (s : J → O) :
    Good (P.post s) (fun x j => f x (s j)) := by
  refine ⟨⟨h.1.1,fun j => h.1.2 (s j)⟩,fun x => ?_⟩
  obtain ⟨w,hg,ho⟩ := h.2 x
  exact ⟨w,hg,fun j => ho (s j)⟩

def reroute (s : I → Option J) : I ⊕ ℕ → Ref J :=
  Sum.elim (fun i => (s i).map Sum.inl) (some ∘ Sum.inr)

def pre (P : DAG K I O) (s : I → Option J) : DAG K J O :=
  ⟨P.count,fun i => (P.gate i).route (reroute s),fun o => (P.output o).bind (reroute s)⟩

theorem reroute_safe {r : Ref I} (hr : Before n r) (s : I → Option J) :
    Before n (r.bind (reroute s)) := by
  rcases r with _|(_|j)
  · intro j; simp
  · intro j; simp [reroute]
  · intro i hi
    have he : j=i := Sum.inr.inj (Option.some.inj hi)
    exact he ▸ hr j rfl

theorem reroute_eq (s : I → Option J) (x : J → K) (w : ℕ → K) :
    wires (reroute s) (Sum.elim x w) = Sum.elim (wires s x) w := by
  funext i
  cases i with
  | inl j =>
    simp only [wires,reroute,Sum.elim_inl]
    cases s j <;> rfl
  | inr => rfl

theorem Good.pre (h : Good P f) (s : I → Option J) :
    Good (P.pre s) (fun x => f (wires s x)) := by
  refine ⟨⟨fun i => ⟨reroute_safe (h.1.1 i).1 s,reroute_safe (h.1.1 i).2 s⟩,
    fun o => reroute_safe (h.1.2 o) s⟩,fun x => ?_⟩
  obtain ⟨w,hg,ho⟩ := h.2 (wires s x)
  refine ⟨w,fun i => ?_,fun o => ?_⟩
  · simp only [DAG.pre,Gate.run_route,reroute_eq]; exact hg i
  · simp only [DAG.pre,read_bind,reroute_eq];exact ho o

theorem Good.input (h : Good P f) (s : I → J) :
    Good (P.pre (some ∘ s)) (fun x => f (x ∘ s)) := h.pre (some ∘ s)

def retain (P : DAG K I O) (s : J → Option I) : DAG K I (J ⊕ O) :=
  ⟨P.count,P.gate,Sum.elim (fun j => (s j).map Sum.inl) P.output⟩

theorem Good.retain (h : Good P f) (s : J → Option I) :
    Good (P.retain s) (fun x => Sum.elim (wires s x) (f x)) := by
  refine ⟨⟨h.1.1,?_⟩,fun x => ?_⟩
  · rintro (j|o)
    · intro a; simp [DAG.retain]
    · exact h.1.2 o
  obtain ⟨w,hg,ho⟩ := h.2 x
  refine ⟨w,hg,?_⟩
  rintro (j|o)
  · simp only [DAG.retain,Sum.elim_inl,wires]
    cases s j <;> rfl
  · exact ho o

theorem before_mono {r : Ref I} (hr : Before n r) (h : n ≤ m) :
    Before m r := fun j hj => (hr j hj).trans_le h

theorem before_eq {r : Ref I} (hr : Before n r) (x : I → K) {u v : ℕ → K}
    (h : ∀ j < n, u j=v j) :
    read (Sum.elim x u) r = read (Sum.elim x v) r := by
  rcases r with _|(i|j)
  · rfl
  · rfl
  · exact h j (hr _ rfl)

theorem within_eq {g : Gate K (I ⊕ ℕ)} (hg : Within n g)
    (x : I → K) {u v : ℕ → K} (h : ∀ j < n, u j=v j) :
    g.run (Sum.elim x u) = g.run (Sum.elim x v) := by
  rw [Gate.run,Gate.run,before_eq hg.1 x h,before_eq hg.2 x h]

end DAG
end BSV2.Appendix.Gen
