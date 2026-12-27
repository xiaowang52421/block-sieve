import BSV2.AppendixDAG

/-! Concatenating gate intervals only relabels their two operand fields. -/
namespace BSV2.Appendix.Gen.DAG
variable {K I O J : Type} [CommRing K] {n m : ℕ}

def offset (s : I → Ref J) (n : ℕ) : I ⊕ ℕ → Ref J :=
  Sum.elim s (fun a => some (.inr (n+a)))

theorem offset_safe {s : I → Ref J} (hs : ∀ i, Before n (s i))
    {r : Ref I} (hr : Before m r) :
    Before (n+m) (r.bind (offset s n)) := by
  rcases r with _|(i|j)
  · intro a; simp
  · exact before_mono (hs i) (Nat.le_add_right _ _)
  · intro a ha
    have he : n+j=a := Sum.inr.inj (Option.some.inj ha)
    exact he ▸ Nat.add_lt_add_left (hr j rfl) _

theorem offset_eq {s : I → Ref J} {x : J → K} {y : I → K} {u v : ℕ → K}
    (hs : ∀ i, read (Sum.elim x u) (s i)=y i) (h : ∀ j, u (n+j)=v j) :
    wires (offset s n) (Sum.elim x u) = Sum.elim y v := by
  funext i
  cases i with
  | inl i => exact hs i
  | inr j => exact h j

def seq (P : DAG K I J) (Q : DAG K J O) : DAG K I O where
  count := P.count+Q.count
  gate i := if h : i.val<P.count then P.gate ⟨i.val,h⟩ else
    (Q.gate ⟨i.val-P.count,by omega⟩).route (offset P.output P.count)
  output o := (Q.output o).bind (offset P.output P.count)

omit [CommRing K] in
theorem seq_safe {P : DAG K I J} {Q : DAG K J O} (h : P.Safe) (k : Q.Safe) :
    (P.seq Q).Safe := by
  refine ⟨fun i => ?_,fun o => offset_safe h.2 (k.2 o)⟩
  change Fin (P.count+Q.count) at i
  simp only [seq]
  split
  · next hi => exact h.1 ⟨i.val,hi⟩
  · next hi =>
    have hs := k.1 ⟨i.val-P.count,by omega⟩
    exact ⟨before_mono (offset_safe h.2 hs.1) (by dsimp only; omega),
      before_mono (offset_safe h.2 hs.2) (by dsimp only;omega)⟩

theorem Good.seq {P : DAG K I J} {Q : DAG K J O}
    {f : (I → K) → J → K} {g : (J → K) → O → K}
    (h : P.Good f) (k : Q.Good g) :
    (P.seq Q).Good (fun x => g (f x)) := by
  refine ⟨seq_safe h.1 k.1,fun x => ?_⟩
  obtain ⟨u,hu,he⟩ := h.2 x
  obtain ⟨v,hv,hd⟩ := k.2 (f x)
  let w := fun i : ℕ => if i < P.count then u i else v (i-P.count)
  have h1 : ∀ i < P.count,w i=u i := fun _ hi => ite_eq_left hi
  have h2 : ∀ j,w (P.count+j)=v j := fun _ => by simp [w]
  have hw := offset_eq (s:=P.output) (x:=x) (y:=f x) (fun j =>
    (before_eq (h.1.2 j) x h1).trans (he j)) h2
  refine ⟨w,fun i => ?_,fun o => ?_⟩
  · change Fin (P.count+Q.count) at i
    simp only [DAG.seq]
    split
    · next hi =>
      have heq := within_eq (h.1.1 ⟨i.val,hi⟩) x (u:=w) (v:=u)
        (fun j hj => h1 j (by dsimp only at hj;omega))
      rw [heq,hu,h1 _ hi]
    · next hi =>
      simp only [Gate.run_route,hw,hv,w,ite_eq_right hi]
  · simp only [DAG.seq,read_bind,hw,hd]

def fork (P : DAG K I J) (Q : DAG K I O) : DAG K I (J ⊕ O) :=
  (P.retain some).seq ((Q.pre (some ∘ Sum.inl)).retain (some ∘ Sum.inr))

theorem Good.fork {P : DAG K I J} {Q : DAG K I O}
    {f : (I → K) → J → K} {g : (I → K) → O → K}
    (h : P.Good f) (k : Q.Good g) :
    (P.fork Q).Good (fun x => Sum.elim (f x) (g x)) :=
  (h.retain some).seq ((k.pre (some ∘ Sum.inl)).retain (some ∘ Sum.inr))

end BSV2.Appendix.Gen.DAG
