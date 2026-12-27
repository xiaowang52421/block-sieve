import BSV2.AppendixGateQuery

/-!
All queries on a variable-length script, including the two operands
of each gate, are realized by finite RAM expressions. Causality of
each suffix supplies a uniform bound on the packed accumulator.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X : Type} {Γ : Frame X}
  {K : Type} [CommRing K] [DecidableEq K] {l q : ℕ} [NeZero l] {r : K ≃ Fin q}
  {A B : X → Type} [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)]
  {n : X → ℕ} {a : ∀ x, A x ≃ Fin (Fintype.card (A x))} {w : ∀ x, B x ≃ Fin (n x)}
  {S : ∀ x, Trail l r (a x) (w x)}
  {k : X → ℕ} {P : ∀ x, DAG K (Plane l (k x)) (Plane l (k x))} {F : Phase K l}

namespace OnTrail

def room (S : ∀ x, Trail l r (a x) (w x))
    (P : ∀ x, DAG K (Plane l (k x)) (Plane l (k x))) (x : X) :=
  ((S x).dim+(S x).len)*Fintype.card (A x)^k x + 1 +
    (S x).len*Fintype.card (A x)^k x*((P x).count+1)

theorem roomBound (h : OnTrail Γ S) (b : Child Γ a r F k P) :
    Wide Γ (room S P) := ((h.widthBound b).add (.const 1)).add (h.countBound b)

theorem stride_le (S : ∀ x, Trail l r (a x) (w x))
    (P : ∀ x, DAG K (Plane l (k x)) (Plane l (k x))) (x : X) (i : ℕ)
    (hi : i ≤ (S x).len) :
    stride (((S x).advance i).dim*Fintype.card (A x)^k x)
      (((S x).advance i).block (P x)).count ≤ room S P x := by
  unfold stride
  rw [Trail.advance_dim _ _ hi]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl hi)) le_rfl)
    (advanceCount S P x i)

variable [Fintype K]

theorem output {i : ∀ x, Batch (B x) (A x) (k x)} (h : OnTrail Γ S)
    (b : Child Γ a r F k P) (hi : Coded Γ (fun x => prodCode (w x) (wordCode (a x) (k x))) i) :
    Pointer Γ (fun x => (S x).index (k x)) (fun x => ((S x).block (P x)).output (i x)) := by
  refine h.fold (fun x T => Tape.offset (T.index (k x)) ((T.block (P x)).output (i x)))
    (h.roomBound b) ?_ ?_ ?_
  · intro x j hj
    have hs := ((S x).advance j).block_safe F (b.good x)
    exact (Tape.offset_lt _ (hs.2 (i x))).le.trans (stride_le S P x j hj)
  · intro Y Δ f p T ht hz
    exact (ht.finish (b.scope p) hz).output (.refl _) (hi.scope p)
  · intro Y Δ f p T ht hp hv
    have hu := ht.instr (b.scope p) hp
    have hy : Pointer Δ (fun y => ((T y).next (hp y)).index (k (f y)))
        (fun y => (((T y).next (hp y)).block (P (f y))).output (i (f y))) := hv
    exact (hy.offset hu.outputs hu.inputs hu.output hu.count).num.congr
      (fun y => by rw [(T y).block_step _ (hp y)];rfl)

theorem query {z : X → ℕ} (h : OnTrail Γ S) (b : Child Γ a r F k P) (hz : Quick Γ z) :
    Fields Γ r (fun x => (S x).index (k x)) (fun x => fetch ((S x).block (P x)) (z x)) := by
  let v := fun x (T : Trail l r (a x) (w x)) => gateNumber r (T.index (k x))
    (T.block (P x)).count (fetch (T.block (P x)) (z x))
  have hr := h.roomBound b
  have hb := ((Bound.const (q*q)).mul hr).mul hr
  apply Fields.unpack (h.dim.num.mul (h.chunk b)) (h.count b)
    (fun x => fetch_safe ((S x).block_safe F (b.good x)) (z x))
  refine h.fold v hb ?_ ?_ ?_
  · intro x j hj
    have hs := fetch_safe (((S x).advance j).block_safe F (b.good x)) (z x)
    have he := stride_le S P x j hj
    exact (number_lt (r:=r) (e:=((S x).advance j).index (k x)) hs).le.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ he) he)
  · intro Y Δ f p T ht he
    have hu := ht.finish (b.scope p) he
    exact (hu.fetch (hz.scope p)).pack hu.inputs hu.count
  · intro Y Δ f p T ht he hv
    let B := b.scope p
    have hu := ht.instr B he
    have hn := (ht.next he).count B
    have hs := Fields.unpack (r:=r) (c:=fun y => ((T y).next (he y)).index (k (f y)))
      hu.outputs hn (fun y => fetch_safe
        (((T y).next (he y)).block_safe F (B.good y)) (z (f y))) hv
    have hy := hu.fetchStep (Q:=fun y => ((T y).next (he y)).block (P (f y)))
      (hz.scope p) hn hs
    exact (hy.pack hu.inputs (hu.count.add hn)).congr (fun y => by
      dsimp only [v];rw [(T y).block_step _ (he y)];rfl)

theorem indexed (h : OnTrail Γ S) (b : Child Γ a r F k P) :
    Indexed Γ r (fun x => (S x).index (k x))
      (fun x => prodCode (w x) (wordCode (a x) (k x))) (fun x => (S x).block (P x)) := by
  have hn := h.count b
  have hw := h.chunk b
  refine ⟨h.dim.num.mul hw,h.outputs.num.mul hw,hn,?_,
    fun _ _ _ t _ hi => (h.scope t).output (b.scope t) hi⟩
  intro Y Δ f t i hi
  exact ((h.scope t).query (b.scope t) (((hn.scope t).sub (.const 1)).sub hi)).congr
    (fun _ => fetch_at ..)

end OnTrail
end BSV2.Appendix.Gen.Emit
