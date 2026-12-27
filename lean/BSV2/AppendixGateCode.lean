import BSV2.AppendixRowCode

/-! Arithmetic realization of an actual row transition at finite width.
The validation language deliberately evaluates all dense sums; this work
is part of the capped precomputation, not the fast gate generator. -/
namespace BSV2.Appendix.Gen
open RAM Matrix
variable {K X : Type} [CommRing K] [Fintype K] {s : X → Mem}
  {D I : X → Type} [∀ x, Fintype (D x)] {l q : ℕ} [NeZero l]
  {n d : X → ℕ} {r : K ≃ Fin q} {a : ∀ x, D x ≃ Fin (Fintype.card (D x))}
  {e : ∀ x, I x ≃ Fin (n x)} {u : ∀ x, RowsAt K (D x) (I x) (d x)}
  {y : ∀ x, Columns (d x) (D x)} {g : ∀ x, Instr K (D x) l (I x)}

theorem Entries.apply {M : ∀ x, Matrix (D x) (D x) K}
    (h : Entries s r a M) (hm : Can s (fun x => Fintype.card (D x))) (hd : Can s d)
    {i : ∀ x, Option (I x)} (hu : Packed s r a d e u)
    (hi : Given s (fun x => optCode (e x)) i)
    (hy : Given s (fun x => rowOrder (a x) (d x)) y) :
    Known s r (fun x => (power (M x) (d x)).mulVec (takeRow (u x) (i x)) (y x)) := by
  refine Known.sum (hm.pow hd) (fun x => rowOrder (a x) (d x))
    (fun x z => power (M x) (d x) (y x) z * takeRow (u x) (i x) z) ?_
  intro Y t f p z hz
  exact ((h.tensor hm hd) p (hy.scope p) hz).mul
    ((hu.scope p).take (hm.scope p) (hd.scope p) (hi.scope p) hz)

def draftRun {D : Type} [Fintype D] (F : Phase K l) (d : ℕ) (z : Draft K D l)
    (u v : Columns d D → K) : Columns d D → K :=
  match z with
  | .inl p => fun i => p.1*u i+p.2*v i
  | .inr (.inl p) => (power p.1 d).mulVec u
  | .inr (.inr p) =>
    (power ((cartesian (1 : Matrix (Fin (Fintype.card D/l)) _ K)
      (digitMatrix F)).submatrix p.1 p.1) d).mulVec u

omit [Fintype K] [NeZero l] in
theorem draft_run {D : Type} [Fintype D] (F : Phase K l) (d : ℕ) (z : Op K D l)
    (u v : Columns d D → K) :
    draftRun F d (eraseOp z) u v = applyOp F d z u v := by
  rcases z with _|(_|_) <;> rfl

theorem Ready.run (F : Phase K l) (hg : Ready s r a e g)
    (hm : Can s (fun x => Fintype.card (D x))) (hd : Can s d)
    (hu : Packed s r a d e u) (hy : Given s (fun x => rowOrder (a x) (d x)) y) :
    Known s r (fun x => runGate F (d x) (g x) (u x) (y x)) := by
  let h := fun x => (r (draftRun F (d x) (eraseOp (g x).1)
    (takeRow (u x) (g x).2.1) (takeRow (u x) (g x).2.2) (y x))).val
  refine (Given.draft (v:=h) hg.op hm ?_ ?_ ?_).congr (b:=fun x =>
    (r (runGate F (d x) (g x) (u x) (y x))).val) (fun x => by unfold h;rw [draft_run];rfl)
  · intro Y t f p z hz he
    have hx : Known t r (fun i => (z i).1) := hz.fst (.const q)
    have hw : Known t r (fun i => (z i).2) := hz.snd (.const q)
    have hL := (hu.take hm hd hg.left hy).scope p
    have hR := (hu.take hm hd hg.right hy).scope p
    exact ((hx.mul hL).add (hw.mul hR)).num.congr (fun i => by unfold h;rw [he];rfl)
  · intro Y t f p z hz he
    have hA := hm.scope p
    have ht := Given.fst (c:=fun i => matrixCode r (a (f i)))
      (d:=fun i => funCode (prodCode (a (f i)) (a (f i))) (a (f i))) (p:=z)
      hz (hA.pow (hA.mul hA))
    have hl := (Entries.table hA ht).apply hA (hd.scope p) (hu.scope p) (hg.left.scope p)
      (hy.scope p)
    exact hl.num.congr (fun i => by unfold h;rw [he];rfl)
  · intro Y t f p z hz he
    have hA := hm.scope p
    have hb := hA.splitWidth l
    let b := fun i => splitCode (D (f i)) l
    have ht := Given.fst (c:=fun i => funCode (a (f i)) (b i))
      (d:=fun i => funCode (b i) (a (f i))) (p:=z) hz (hA.pow hb)
    have hl := (Entries.along r F hA ht).apply hA (hd.scope p) (hu.scope p) (hg.left.scope p)
      (hy.scope p)
    exact hl.num.congr (fun i => by unfold h;rw [he];rfl)

theorem Ready.next (F : Phase K l) (hg : Ready s r a e g)
    (hm : Can s (fun x => Fintype.card (D x))) (hd : Can s d) (hn : Can s n)
    (hu : Packed s r a d e u) :
    Packed s r a d (fun x => optCode (e x)) (fun x => next F (d x) (g x) (u x)) := by
  apply Packed.build (hn.add (.const 1)) hm hd
  intro Y t f p i z hi hz
  refine hi.eqNone.casesOn (a:=fun y =>
    (r (Gen.next F (d (f y)) (g (f y)) (u (f y)) (i y) (z y))).val) ?_ ?_
  · intro Z v w q he
    have h := (hg.scope (p.trans q)).run F (hm.scope (p.trans q)) (hd.scope (p.trans q))
      (hu.scope (p.trans q)) (hz.scope q)
    exact h.num.congr (fun y => by rw [he];rfl)
  · intro Z v w q he
    have h := (hu.scope (p.trans q)).get (hm.scope (p.trans q)) (hd.scope (p.trans q))
      ((hi.scope q).the he) (hz.scope q)
    refine h.num.congr ?_
    intro y
    exact congrArg (fun i' =>
      (r (Gen.next F (d (f (w y))) (g (f (w y))) (u (f (w y))) i' (z (w y)))).val)
        (Option.some_get (Option.isSome_iff_ne_none.mpr (he y)))

end BSV2.Appendix.Gen
