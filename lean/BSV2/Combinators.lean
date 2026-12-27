import BSV2.Transpose

/-! Composition, disjoint copies, dot products, and partial permutations. -/
namespace BSV2.Feasible
open Finset
variable {R I J K O A : Type} [CommRing R] {a b : ℕ} {f : (I → R) → O → R}

theorem mono (hf : Feasible f a) (h : a ≤ b) : Feasible f b := by
  obtain ⟨P,he,ha⟩ := hf
  exact ⟨P, he, ha.trans h⟩

theorem congr (hf : Feasible f a) {g : (I → R) → O → R} (h : ∀ x i, f x i = g x i) :
    Feasible g a := by
  rw [← show f=g from funext (fun x => funext (h x))]
  exact hf

theorem copy (s : O → Option I) : Feasible (R:=R) (wires s) 0 :=
  ⟨.finish s,rfl,le_rfl⟩

theorem permute (s : O → I) : Feasible (R:=R) (fun x i => x (s i)) 0 :=
  copy (some ∘ s)

theorem zero : Feasible (R:=R) (I:=I) (O:=O) (fun _ _ => 0) 0 := copy (fun _ => none)

theorem pre (hf : Feasible f a) (s : I → Option J) :
    Feasible (fun x => f (wires s x)) a := by
  obtain ⟨P,rfl,ha⟩ := hf
  exact ⟨P.pre s,funext (P.run_pre s),by simpa using ha⟩

theorem input (hf : Feasible f a) (s : I → J) : Feasible (fun x => f (x ∘ s)) a :=
  hf.pre (some ∘ s)

theorem post (hf : Feasible f a) (s : A → O) : Feasible (fun x i => f x (s i)) a := by
  obtain ⟨P,rfl,ha⟩ := hf
  exact ⟨P.post s,funext (P.run_post s),by simpa using ha⟩

theorem seq (hf : Feasible f a) {g : (O → R) → J → R} (hg : Feasible g b) :
    Feasible (fun x => g (f x)) (a+b) := by
  obtain ⟨P,rfl,ha⟩ := hf
  obtain ⟨Q,rfl,hb⟩ := hg
  exact ⟨P.seq Q, funext (P.run_seq Q), by rw [Net.size_seq]; omega⟩

theorem fork (hf : Feasible f a) {g : (I → R) → J → R} (hg : Feasible g b) :
    Feasible (fun x => Sum.elim (f x) (g x)) (a+b) := by
  obtain ⟨P,rfl,ha⟩ := hf
  obtain ⟨Q,rfl,hb⟩ := hg
  exact ⟨P.fork Q, funext (P.run_fork Q), by rw [Net.size_fork]; omega⟩

theorem stack_on {A : J → Type} (s : Finset J)
    (g : ∀ j, (I → R) → A j → R) (cost : J → ℕ)
    (hg : ∀ j ∈ s, Feasible (g j) (cost j)) :
    ∃ P : Net R I (Sigma A), (∀ j ∈ s, ∀ x i, P.run x ⟨j,i⟩ = g j x i) ∧
        P.size ≤ ∑ j ∈ s, cost j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.finish (fun _ => none),by simp,by simp [Net.size]⟩
  | @insert j s hj ih =>
    obtain ⟨P,hP,hp⟩ := hg j (mem_insert_self ..)
    obtain ⟨Q,hQ,hq⟩ := ih (fun i h => hg i (mem_insert_of_mem h))
    let sel (a : Sigma A) : A j ⊕ Sigma A :=
      if he : a.1=j then .inl (he ▸ a.2) else .inr a
    refine ⟨(P.fork Q).post sel,?_,?_⟩
    · intro k hk x i
      rw [Net.run_post, Function.comp_apply, Net.run_fork,hP]
      by_cases he : k=j
      · subst k
        simp [sel]
      · simp only [sel,dite_eq_right he,Sum.elim_inr]
        exact hQ _ (mem_insert.mp hk |>.resolve_left he) _ _
    · rw [Net.size_post,Net.size_fork,sum_insert hj]
      omega

theorem stack [Fintype J] {A : J → Type}
    (g : ∀ j, (I → R) → A j → R) (cost : J → ℕ)
    (hg : ∀ j, Feasible (g j) (cost j)) :
    Feasible (fun x (a : Sigma A) => g a.1 x a.2) (∑ j, cost j) := by
  obtain ⟨P,hP,hk⟩ := stack_on univ g cost (fun j _ => hg j)
  exact ⟨P, funext (fun x => funext (fun ⟨j,i⟩ => hP j (mem_univ _) x i)),hk⟩

theorem blocks [Fintype J] (g : J → (I → R) → O → R) (cost : J → ℕ)
    (hg : ∀ j, Feasible (g j) (cost j)) :
    Feasible (fun x (a : J × O) => g a.1 x a.2) (∑ j, cost j) :=
  (stack (A:=fun _ => O) g cost hg).post (fun a : J × O => ⟨a.1,a.2⟩)

theorem replicate [Fintype J] (hf : Feasible f a) :
    Feasible (fun (x : J × I → R) (q : J × O) => f (fun i => x (q.1,i)) q.2)
      (Fintype.card J*a) := by
  have h := blocks (fun j : J => fun x : J × I → R => f (fun i => x (j,i)))
    (fun _ => a) (fun j => hf.input (fun i => (j,i)))
  simpa using h

theorem single (g : Gate R I) : Feasible (fun x (_ : Unit) => g.run x) 1 :=
  ⟨.gate g (.finish (fun _ => some none)), rfl, le_rfl⟩

theorem layer [Fintype O] (g : O → Gate R I) :
    Feasible (fun x o => (g o).run x) (Fintype.card O) := by
  have h := (blocks (fun o x (_ : Unit) => (g o).run x) (fun _ => 1)
    (fun o => single (g o))).post (fun o => (o,()))
  simpa using h

theorem combine [Fintype O] (hf : Feasible f a) {g : (I → R) → O → R}
    (hg : Feasible g b) (u v : O → R) :
    Feasible (fun x o => u o*f x o + v o*g x o) (a+b+Fintype.card O) :=
  (hf.fork hg).seq (layer (I:=O ⊕ O) (fun o => ⟨u o,some (.inl o),v o,some (.inr o)⟩))

theorem add [Fintype O] (hf : Feasible f a) {g : (I → R) → O → R} (hg : Feasible g b) :
    Feasible (fun x o => f x o + g x o) (a+b+Fintype.card O) := by
  simpa using hf.combine hg (fun _ => 1) (fun _ => 1)

theorem mul [Fintype O] (hf : Feasible f a) (u : O → R) :
    Feasible (fun x o => u o*f x o) (a+Fintype.card O) := by
  simpa using hf.combine zero u (fun _ => 0)

/-- A dot product needs one binary multiply-add per term. -/
theorem dot_on (s : Finset J) (u : J → R) (i : J → Option I) :
    Feasible (fun x (_ : Unit) => ∑ j ∈ s, u j * read x (i j)) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (R:=R) (I:=I) (O:=Unit))
  | @insert j s h ih =>
    obtain ⟨P,hP,hk⟩ := ih
    let g : Gate R (I ⊕ Unit) := ⟨u j,(i j).map Sum.inl,1,some (.inr ())⟩
    obtain ⟨Q,hQ,hq⟩ := single g
    refine ⟨(P.retain some).seq Q,?_,?_⟩
    · funext x _
      rw [Net.run_seq,hQ,Net.run_retain,hP,sum_insert h]
      unfold g Gate.run
      cases i j <;> simp [wires]
    · rw [Net.size_seq,Net.size_retain,card_insert_of_notMem h]
      omega

theorem sparse_rows [Fintype O] (s : O → Finset J) (u : O → J → R) (i : O → J → Option I) :
    Feasible (fun x o => ∑ j ∈ s o, u o j * read x (i o j)) (∑ o, (s o).card) :=
  (blocks _ _ (fun o => dot_on (s o) (u o) (i o))).post (fun o => (o,()))

theorem matrix [Fintype I] [Fintype O] (M : O → I → R) :
    Feasible (fun x o => ∑ i, M o i * x i) (Fintype.card O * Fintype.card I) := by
  simpa using sparse_rows (fun _ => univ) M (fun _ i => some i)

end BSV2.Feasible

