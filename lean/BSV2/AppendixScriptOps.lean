import BSV2.AppendixRoutingPaths

/-! Closure operations on fixed scripts. Each witness is one finite script
working simultaneously for every f, including f = 0. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K I J O A X : Type} [CommRing K] [Fintype X] {l a b : ℕ} {F : Phase K l}

abbrev RowsAt (K X I : Type) (f : ℕ) := I → Columns f X → K
abbrev MapAt (K X I O : Type) := ∀ f : ℕ, RowsAt K X I f → RowsAt K X O f

def Has (F : Phase K l) {I O : Type} (g : MapAt K X I O) (n : ℕ) : Prop :=
  ∃ P : Script K X l I O, P.calls ≤ n ∧ ∀ f, P.run F f = g f

namespace Has
variable {g : MapAt K X I O}

theorem mono (h : Has F g a) (ha : a ≤ b) : Has F g b := by
  obtain ⟨P,hp,he⟩ := h
  exact ⟨P,hp.trans ha,he⟩

theorem congr (h : Has F g a) {g' : MapAt K X I O}
    (e : ∀ f x i j, g f x i j = g' f x i j) : Has F g' a := by
  have he : g = g' := by funext f x i j; exact e f x i j
  rwa [← he]

theorem input (h : Has F g a) (s : I → J) :
    Has F (X:=X) (fun f x => g f (x ∘ s)) a := by
  obtain ⟨P,hp,he⟩ := h
  refine ⟨P.pre (some ∘ s),by simpa using hp,fun f => ?_⟩
  funext x
  rw [Script.run_pre,he]
  rfl

theorem post (h : Has F g a) (s : J → O) :
    Has F (X:=X) (fun f x => g f x ∘ s) a := by
  obtain ⟨P,hp,he⟩ := h
  refine ⟨P.post s,by simpa using hp,fun f => ?_⟩
  funext x
  rw [Script.run_post,he]

theorem seq (h : Has F g a) {k : MapAt K X O J} (hk : Has F k b) :
    Has F (X:=X) (fun f x => k f (g f x)) (a+b) := by
  obtain ⟨P,hp,he⟩ := h
  obtain ⟨Q,hq,hf⟩ := hk
  refine ⟨P.seq Q,by rw [Script.calls_seq];omega,fun f => ?_⟩
  funext x
  rw [Script.run_seq,he,hf]

theorem fork (h : Has F g a) {k : MapAt K X I J} (hk : Has F k b) :
    Has F (X:=X) (fun f x => Sum.elim (g f x) (k f x)) (a+b) := by
  obtain ⟨P,hp,he⟩ := h
  obtain ⟨Q,hq,hf⟩ := hk
  refine ⟨P.fork Q,by rw [Script.calls_fork];omega,fun f => ?_⟩
  funext x
  rw [Script.run_fork,he,hf]

theorem copy (F : Phase K l) (X : Type) [Fintype X] (s : O → I) :
    Has F (X:=X) (fun _ x => x ∘ s) 0 := ⟨.done (some ∘ s),le_rfl,fun _ => rfl⟩

theorem zero (F : Phase K l) (X : Type) [Fintype X] :
    Has F (X:=X) (I:=I) (O:=O) (fun _ _ => 0) 0 :=
  ⟨.done (fun _ => none),le_rfl,fun _ => rfl⟩

theorem one (F : Phase K l) (g : Instr K X l I) :
    Has F (X:=X) (fun f x (_ : Unit) => runGate F f g x) (cost g) :=
  ⟨.put g (.done (fun _ => some none)),le_rfl,fun _ => rfl⟩

theorem stack_on (s : Finset A) (p : A → MapAt K X I O) (n : A → ℕ)
    (h : ∀ j ∈ s, Has F (p j) (n j)) :
    ∃ P : Script K X l I (A × O), P.calls ≤ ∑ j ∈ s, n j ∧
      ∀ j ∈ s, ∀ f x i, P.run F f x (j,i) = p j f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.done (fun _ => none),by simp [Script.calls],by simp⟩
  | @insert j s hj ih =>
    obtain ⟨P,hp,he⟩ := h j (mem_insert_self ..)
    obtain ⟨Q,hq,hf⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    let r := fun z : A × O => if z.1=j then Sum.inl z.2 else Sum.inr z
    refine ⟨(P.fork Q).post r,?_,?_⟩
    · rw [Script.calls_post,Script.calls_fork,sum_insert hj];omega
    intro k hk f x i
    rw [Script.run_post,Script.run_fork,he,Function.comp_apply]
    by_cases e : k=j
    · subst k; simp [r]
    · simp only [r,ite_eq_right e,Sum.elim_inr]
      exact hf k ((mem_insert.mp hk).resolve_left e) f x i

theorem stack [Fintype A] {p : A → MapAt K X I O} {n : A → ℕ}
    (h : ∀ j, Has F (p j) (n j)) :
    Has F (X:=X) (O:=A × O) (fun f x y => p y.1 f x y.2) (∑ j, n j) := by
  obtain ⟨P,hp,he⟩ := stack_on univ p n (fun j _ => h j)
  exact ⟨P,hp,fun f => funext fun x => funext fun ⟨j,i⟩ => he j (mem_univ _) f x i⟩

theorem layer [Fintype O] (F : Phase K l) (r : O → Instr K X l I) :
    Has F (X:=X) (fun f x i => runGate F f (r i) x) (∑ i, cost (r i)) :=
  (stack (p:=fun i f x (_ : Unit) => runGate F f (r i) x)
    (n:=fun i => cost (r i)) (fun i => one F (r i))).post (fun i => (i,()))

theorem combine [Fintype O] {k : MapAt K X I O}
    (hg : Has F g a) (hk : Has F k b) (s t : O → K) :
    Has F (X:=X) (fun f x i j => s i*g f x i j + t i*k f x i j) (a+b) := by
  let r : O → Instr K X l (O ⊕ O) := fun i => (.inl (s i,t i),some (.inl i),some (.inr i))
  have h := (hg.fork hk).seq (layer F r)
  have hz : (∑ i, cost (r i)) = 0 := sum_eq_zero fun _ _ => rfl
  rw [hz,add_zero] at h
  exact h

theorem add [Fintype O] {k : MapAt K X I O} (hg : Has F g a) (hk : Has F k b) :
    Has F (X:=X) (fun f x i j => g f x i j + k f x i j) (a+b) :=
  (hg.combine hk (fun _ => 1) (fun _ => 1)).congr fun _ _ _ _ => by rw [one_mul,one_mul]

theorem scale [Fintype O] (hg : Has F g a) (s : O → K) :
    Has F (X:=X) (fun f x i j => s i*g f x i j) a :=
  (hg.combine (zero F X) s (fun _ => 0)).congr fun _ _ _ _ => by rw [zero_mul,add_zero]

theorem sum_on [Fintype O] (s : Finset A) (p : A → MapAt K X I O) (n : A → ℕ)
    (h : ∀ j, Has F (p j) (n j)) :
    Has F (X:=X) (fun f x i z => ∑ j ∈ s, p j f x i z) (∑ j ∈ s, n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero F X
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j).add ih

theorem sum [Fintype O] [Fintype A] {p : A → MapAt K X I O} {n : A → ℕ}
    (h : ∀ j, Has F (p j) (n j)) :
    Has F (X:=X) (fun f x i z => ∑ j, p j f x i z) (∑ j, n j) := sum_on univ p n h

theorem linear [Fintype O] [Fintype A] (F : Phase K l) (X : Type) [Fintype X]
    (s : O → A → I) (w : O → A → K) :
    Has F (X:=X) (fun _ x i z => ∑ j, w i j*x (s i j) z) 0 := by
  simpa only [sum_const_zero] using sum (F:=F) (X:=X)
    (p:=fun j _ x i z => w i j*x (s i j) z) (n:=fun _ => 0)
    (fun j => (copy F X (fun i => s i j)).scale (fun i => w i j))

end Has

theorem Path.script {D : Matrix X X K} (h : Path F a D) :
    Has F (X:=X) (I:=Unit) (O:=Unit) (fun f x _ => (power D f).mulVec (x ())) a := by
  induction h with
  | sparse p => exact Has.one F ((.inr (.inl p),some (),none) : Instr K X l Unit)
  | call e => exact Has.one F ((.inr (.inr e),some (),none) : Instr K X l Unit)
  | mul _ _ i j =>
    rw [add_comm]
    exact (j.seq i).congr fun f x _ y => congrFun (power_mulVec _ _ f (x ())).symm y
  | mono _ ha ih => exact ih.mono ha

theorem Path.copies [Fintype I] {D : Matrix X X K} (h : Path F a D) :
    Has F (X:=X) (I:=I) (fun f x i => (power D f).mulVec (x i)) (Fintype.card I*a) := by
  let g : I → MapAt K X I Unit := fun i f x _ => (power D f).mulVec (x i)
  have h1 := Has.stack (p:=g) (n:=fun _ => a) (fun i => h.script.input (fun _ => i))
  rw [sum_const,card_univ,smul_eq_mul] at h1
  exact h1.post (fun i => (i,()))

end BSV2.Appendix.Gen
