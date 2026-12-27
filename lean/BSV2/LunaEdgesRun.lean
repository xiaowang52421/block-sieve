import BSV2.LunaEdgesReverse

/-! Array-backed scatter-add along the enumerated edges. -/
namespace BSV2.Row
open SparseCount Coding Finset
variable {R : Type} [CommRing R]

/-- A single read-modify-write on a fixed-size array. -/
def vectorPush {L : ℕ} (z : Vector R L) (j : Fin L) (w : R) : Vector R L :=
  z.set j.val (z.get j + w) j.isLt

theorem vectorPush_get {L : ℕ} (z : Vector R L) (j t : Fin L) (w : R) :
    (vectorPush z j w).get t = z.get t + if j = t then w else 0 := by
  change (z.set j.val (z.get j + w) j.isLt)[t.val] = _
  rw [Vector.getElem_set]
  by_cases h : j = t
  · subst t
    simp
  · have hn : j.val ≠ t.val := fun he => h (Fin.ext he)
    simp [hn,h]
    rfl

theorem vectorPush_cell_get {J : Type} [DecidableEq J] {L : ℕ}
    (F : J ≃ Fin L) (z : Vector R L) (j t : J) (w : R) :
    (vectorPush z (F j) w).get (F t) =
      z.get (F t) + if j = t then w else 0 := by
  rw [vectorPush_get]
  by_cases h : j = t
  · subst t
    simp
  · have hn : F j ≠ F t := fun he => h (F.injective he)
    simp [hn,h]

/-- The sum recorded by a loop whose step adds a fixed contribution. -/
theorem finRange_fold_read {σ : Type} {n : ℕ} (read : σ → R)
    (step : Fin n → σ → σ) (f : Fin n → R)
    (hs : ∀ a z, read (step a z) = read z + f a) (z : σ) :
    read ((List.finRange n).foldl (fun s a => step a s) z) =
      read z + ∑ a : Fin n, f a := by
  have aux (l : List (Fin n)) (s : σ) :
      read (l.foldl (fun s a => step a s) s) =
        read s + (l.map f).sum := by
    induction l generalizing s with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons, ih, hs]
      simp only [List.map_cons,List.sum_cons]
      rw [add_assoc]
  rw [aux,← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]

/-- The two outer loops scan addresses and codes. The two inner loops
    visit the coordinate pairs of each accepted edge. -/
def scanEdges {σ J : Type} {N D e : ℕ}
    (p : Fin N → Prop) [DecidablePred p]
    (q : Fin N → Fin D → Prop) [∀ a, DecidablePred (q a)]
    (dst : Fin N → Fin D → Fin e → Fin e → J)
    (w : Fin N → Fin D → Fin e → Fin e → R)
    (push : σ → J → R → σ) (z : σ) : σ :=
  (List.finRange N).foldl (fun s a =>
    if p a then
      (List.finRange D).foldl (fun s d =>
        if q a d then
          (List.finRange e).foldl (fun s r =>
            (List.finRange e).foldl (fun s k =>
              push s (dst a d r k) (w a d r k)) s) s
        else s) s
    else s) z

theorem scanEdges_read {σ J : Type} [DecidableEq J] {N D e : ℕ}
    {p : Fin N → Prop} [DecidablePred p]
    {q : Fin N → Fin D → Prop} [∀ a, DecidablePred (q a)]
    {dst : Fin N → Fin D → Fin e → Fin e → J}
    {w : Fin N → Fin D → Fin e → Fin e → R}
    (read : σ → J → R) (push : σ → J → R → σ)
    (hp : ∀ z j w t, read (push z j w) t = read z t + if j = t then w else 0)
    (z : σ) (t : J) :
    read (scanEdges p q dst w push z) t = read z t +
      ∑ a : Fin N, if p a then
        ∑ d : Fin D, if q a d then
          ∑ r : Fin e, ∑ k : Fin e, if dst a d r k = t then w a d r k else 0
        else 0 else 0 := by
  unfold scanEdges
  apply finRange_fold_read (fun z => read z t)
  intro a s
  by_cases ha : p a
  · simp only [ha,ite_true]
    apply finRange_fold_read (fun z => read z t)
    intro d s
    by_cases hd : q a d
    · simp only [hd,ite_true]
      apply finRange_fold_read (fun z => read z t)
      intro r s
      exact finRange_fold_read (fun z => read z t)
        (fun k s => push s (dst a d r k) (w a d r k))
        (fun k => if dst a d r k = t then w a d r k else 0)
        (fun k s => hp s _ _ _) s
    · simp only [hd,ite_false,add_zero]
  · simp only [ha,ite_false,add_zero]

variable {G e β N L : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Forward array scan. Input and output use the same cell encoding. -/
def edgeForwardRun (E : Address I ≃ Fin N) (F : Cell I e ≃ Fin L)
    (P : Layer I) (M : Op I e R) (S : Finset (Address I))
    (v z : Vector R L) : Vector R L :=
  scanEdges (fun a => E.symm a ∈ S)
    (fun a d => codeDecode d ∈ choices P β (E.symm a))
    (fun a d r _ => (next P (E.symm a) (codeDecode d),r))
    (fun a d r k =>
      M (next P (E.symm a) (codeDecode d),r) (E.symm a,k) * v.get (F (E.symm a,k)))
    (fun s j w => vectorPush s (F j) w) z

theorem edgeForwardRun_read (E : Address I ≃ Fin N) (F : Cell I e ≃ Fin L)
    (P : Layer I) (M : Op I e R) (S : Finset (Address I))
    (v z : Vector R L) (o : Cell I e) :
    (edgeForwardRun (β:=β) E F P M S v z).get (F o) = z.get (F o) +
      goodPart P β M S (fun i => v.get (F i)) o := by
  rw [← edgeForward_eq E P M S (fun i => v.get (F i))]
  exact scanEdges_read (fun z j => z.get (F j))
    (fun s j w => vectorPush s (F j) w)
    (fun s j w t => vectorPush_cell_get F s j t w) z o

/-- Reverse array scan reads each destination and writes to the source. -/
def edgeReverseRun (E : Address I ≃ Fin N) (F : Cell I e ≃ Fin L)
    (P : Layer I) (M : Op I e R) (S : Finset (Address I))
    (v z : Vector R L) : Vector R L :=
  scanEdges (fun a => E.symm a ∈ S)
    (fun a d => codeDecode d ∈ choices P β (E.symm a))
    (fun a _ _ k => (E.symm a,k))
    (fun a d r k =>
      M (next P (E.symm a) (codeDecode d),r) (E.symm a,k) *
        v.get (F (next P (E.symm a) (codeDecode d),r)))
    (fun s j w => vectorPush s (F j) w) z

theorem edgeReverseRun_read (E : Address I ≃ Fin N) (F : Cell I e ≃ Fin L)
    (P : Layer I) (M : Op I e R) (S : Finset (Address I))
    (v z : Vector R L) (i : Cell I e) :
    (edgeReverseRun (β:=β) E F P M S v z).get (F i) = z.get (F i) +
      (goodMatrix P β M S).transpose.mulVec (fun o => v.get (F o)) i := by
  rw [← edgeReverse_eq E P M S (fun o => v.get (F o))]
  exact scanEdges_read (fun z j => z.get (F j))
    (fun s j w => vectorPush s (F j) w)
    (fun s j w t => vectorPush_cell_get F s j t w) z i

omit [CommRing R] in
theorem vector_replicate_get {L : ℕ} (w : R) (j : Fin L) :
    (Vector.replicate L w).get j = w := by
  change (Array.replicate L w)[j.val] = w
  simp
theorem edgeForwardRun_zero (E : Address I ≃ Fin N) (F : Cell I e ≃ Fin L)
    (P : Layer I) (M : Op I e R) (S : Finset (Address I))
    (v : Vector R L) (o : Cell I e) :
    (edgeForwardRun (β:=β) E F P M S v (Vector.replicate L 0)).get (F o) =
      goodPart P β M S (fun i => v.get (F i)) o := by
  simpa only [vector_replicate_get,zero_add] using edgeForwardRun_read (β:=β) E F P M S v (Vector.replicate L 0) o

theorem edgeReverseRun_zero (E : Address I ≃ Fin N) (F : Cell I e ≃ Fin L)
    (P : Layer I) (M : Op I e R) (S : Finset (Address I))
    (v : Vector R L) (i : Cell I e) :
    (edgeReverseRun (β:=β) E F P M S v (Vector.replicate L 0)).get (F i) =
      (goodMatrix P β M S).transpose.mulVec (fun o => v.get (F o)) i := by
  simpa only [vector_replicate_get,zero_add] using edgeReverseRun_read (β:=β) E F P M S v (Vector.replicate L 0) i

end BSV2.Row







