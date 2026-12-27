import BSV2.AppendixDAGChain

/-!
Concatenation of disjoint calls with unequal output shapes and gate counts.
The start of each call is the prefix sum of its predecessors' sizes. The
identities for local and global addresses allow an ordered scan without
evaluating the inverse sigma equivalence once per gate.
-/
namespace BSV2.Appendix.Gen.DAG
open Finset
variable {K I : Type} [CommRing K] {m n b : ℕ} {O : Fin m → Type}

def start (w : Fin m → ℕ) (a : Fin m) := ∑ i : Fin a.val, w (i.castLE a.isLt.le)

theorem start_bound (w : Fin m → ℕ) (a : Fin m) :
    start w a + w a ≤ ∑ i, w i := by
  have h := sum_le_sum_of_subset (f:=w)
    (subset_univ (univ.map (Fin.castLEEmb (show a.val+1 ≤ m from a.isLt))))
  rw [sum_map,Fin.sum_univ_castSucc] at h
  exact h

theorem index_eq (w : Fin m → ℕ) (a : Fin m) (j : Fin (w a)) :
    (finSigmaFinEquiv (n:=w) ⟨a,j⟩).val = start w a + j.val := finSigmaFinEquiv_apply _

def shift (n : ℕ) : I ⊕ ℕ → Ref I := offset (some ∘ Sum.inl) n

theorem shift_safe {r : Ref I} (hr : Before n r) (b : ℕ) :
    Before (b+n) (r.bind (shift b)) := offset_safe (fun _ _ h => by cases h) hr

theorem shift_eq (x : I → K) {u v : ℕ → K} {r : Ref I} (hr : Before n r)
    (h : ∀ j < n, u (b+j)=v j) :
    read (Sum.elim x u) (r.bind (shift b)) = read (Sum.elim x v) r := by
  rcases r with _|(_|j)
  · rfl
  · rfl
  · exact h j (hr j rfl)

theorem shift_gate (x : I → K) {u v : ℕ → K} {g : Gate K (I ⊕ ℕ)} (hg : Within n g)
    (h : ∀ j < n, u (b+j)=v j) :
    (g.route (shift b)).run (Sum.elim x u) = g.run (Sum.elim x v) := by
  simp only [Gate.run,Gate.route,shift_eq x hg.1 h,shift_eq x hg.2 h]

def stack (P : ∀ a, DAG K I (O a)) : DAG K I (Sigma O) where
  count := ∑ a, (P a).count
  gate z :=
    let w := fun a => (P a).count
    let t := (finSigmaFinEquiv (n:=w)).symm z
    ((P t.1).gate t.2).route (shift (start w t.1))
  output o := ((P o.1).output o.2).bind (shift (start (fun a => (P a).count) o.1))

omit [CommRing K] in
theorem stack_gate (P : ∀ a, DAG K I (O a)) (a : Fin m) (j : Fin (P a).count) :
    (stack P).gate (finSigmaFinEquiv (n:=fun a => (P a).count) ⟨a,j⟩) =
      ((P a).gate j).route (shift (start (fun a => (P a).count) a)) := by
  simp only [stack]
  rw [Equiv.symm_apply_apply]

omit [CommRing K] in
theorem stack_safe {P : ∀ a, DAG K I (O a)} (h : ∀ a, (P a).Safe) :
    (stack P).Safe := by
  let w := fun a => (P a).count
  refine ⟨fun z => ?_,fun o => before_mono (shift_safe ((h o.1).2 o.2) _)
    (start_bound w o.1)⟩
  obtain ⟨⟨a,j⟩,rfl⟩ := (finSigmaFinEquiv (n:=w)).surjective z
  rw [stack_gate,index_eq]
  exact ⟨shift_safe ((h a).1 j).1 _,shift_safe ((h a).1 j).2 _⟩

theorem Good.stack {P : ∀ a, DAG K I (O a)} {f : ∀ a, (I → K) → O a → K}
    (h : ∀ a, (P a).Good (f a)) :
    (DAG.stack P).Good (fun x o => f o.1 x o.2) := by
  let w := fun a => (P a).count
  refine ⟨stack_safe (fun a => (h a).1),fun x => ?_⟩
  choose v hv ho using (fun a => (h a).2 x)
  let u := fun i => if hi : i < ∑ a, w a then
    let t := (finSigmaFinEquiv (n:=w)).symm ⟨i,hi⟩
    v t.1 t.2.val else 0
  have lookup (a : Fin m) (i : ℕ) (hi : i < w a) :
      u (start w a+i) = v a i := by
    rw [← index_eq w a ⟨i,hi⟩]
    simp only [u,dite_eq_left (Fin.isLt _),Fin.eta]
    rw [Equiv.symm_apply_apply]
  refine ⟨u,fun z => ?_,fun o => ?_⟩
  · obtain ⟨⟨a,j⟩,rfl⟩ := (finSigmaFinEquiv (n:=w)).surjective z
    rw [stack_gate,index_eq,shift_gate x ((h a).1.1 j)
      (fun i hi => lookup a i (hi.trans j.isLt)),hv,lookup _ _ j.isLt]
  · exact (shift_eq x ((h o.1).1.2 o.2) (lookup o.1)).trans (ho o.1 o.2)

end BSV2.Appendix.Gen.DAG
