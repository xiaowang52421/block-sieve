import BSV2.AppendixCursorCode

/-!
The moving state is a single packed integer. The live dimension and
remaining length are computed fields, never type-level oracles.
-/
namespace BSV2.Appendix.Gen
open RAM Driver
variable {K X : Type} [CommRing K] {s : X → Mem}
  {D O : X → Type} [∀ x, Fintype (D x)] {l q : ℕ} {o : X → ℕ}
  {M : ∀ x, Driver K (D x) l (O x)}
  {S : ∀ x, Cursor (M x) q (o x)}

theorem Can.unpackPair {a b : X → ℕ} (h : Can s (fun x => Nat.pair (a x) (b x))) :
    Can s a ∧ Can s b := by simpa only [Nat.unpair_pair] using h.unpair

structure AtState (s : X → Mem) (S : ∀ x, Cursor (M x) q (o x)) : Prop where
  left : Can s (fun x => (S x).left)
  dim : Can s (fun x => (S x).dim)
  body : Can s (fun x => (S x).body.val)
  data : Can s (fun x => tagged ((S x).state.map ((M x).encode (S x).order)))

theorem AtState.pack (h : AtState s S) : Can s (fun x => (S x).packed) :=
  h.left.pair (h.dim.pair (h.body.pair h.data))

theorem AtState.unpack (h : Can s (fun x => (S x).packed)) : AtState s S := by
  simp only [Cursor.packed] at h
  exact ⟨h.unpackPair.1,h.unpackPair.2.unpackPair.1,h.unpackPair.2.unpackPair.2.unpackPair.1,
    h.unpackPair.2.unpackPair.2.unpackPair.2⟩

namespace Streams
variable [DecidableEq K] [∀ x, DecidableEq (D x)] [NeZero l] {r : K ≃ Fin q}
  {a : ∀ x, D x ≃ Fin (Fintype.card (D x))} {w : ∀ x, O x ≃ Fin (o x)}

theorem forward (h : Streams s r a w M) (hs : AtState s S)
    (hp : ∀ x, 0 < (S x).left) :
    AtState s (fun x => (S x).proceed r (a x)) := by
  have hm := hs.left.sub (.const 1)
  have hn := hs.dim.add (.const 1)
  have ht := h.alphabet.tape q l hn h.outSize hm
  have hf := (hs.body.div ht).congr
    (b:=fun x => ((S x).split (hp x)).1.val) (fun x => ((S x).split_num (hp x)).1.symm)
  have hb := (hs.body.mod ht).congr
    (b:=fun x => ((S x).split (hp x)).2.val) (fun x => ((S x).split_num (hp x)).2.symm)
  have hd := h.tagged_step (e:=fun x => (S x).order) (x₀:=fun x => (S x).state)
    (k:=fun x => ((S x).split (hp x)).1) hs.dim hf hs.data
  exact AtState.unpack ((hm.pair (hn.pair (hb.pair hd))).congr
    (fun x => ((S x).packed_proceed r (a x) (hp x)).symm))

theorem finish (h : Streams s r a w M) (hs : AtState s S)
    (hp : ∀ x, (S x).left=0) :
    Can s (fun x => (S x).answer r (a x) (w x)) := by
  have hw : Given s (fun x => funCode (w x) (optCode (S x).order))
      (fun x => (S x).wires (w x) (hp x)) :=
    hs.body.congr (fun x => ((S x).wires_num (w x) (hp x)).symm)
  refine (Can.onTag (fun x => (S x).state) (fun x => (M x).encode (S x).order)
    (fun x => (M x).finish ((S x).wires (w x) (hp x))) hs.data ?_).congr
    (fun x => ((S x).final_answer r (a x) (w x) (hp x)).symm)
  intro Y t f p u hu
  exact h.read p (e:=fun y => (S (f y)).order) (u:=u) (hs.dim.scope p) (hw.scope p) hu

theorem execute (h : Streams s r a w M) (hs : AtState s S) :
    Can s (fun x => (S x).answer r (a x) (w x)) := by
  let step := fun x i => (S x).advance r (a x) i
  have hc : Can s (fun x => (step x (S x).left).packed) := by
    refine hs.left.fold (fun x i => (step x i).packed) hs.pack ?_
    intro Y t f p i _ hi hd
    have hs' : AtState t (fun y => step (f y) (i y)) := AtState.unpack hd
    have hz (y : Y) : 0 < (step (f y) (i y)).left := by
      rw [show step (f y) (i y) = _ from rfl,Cursor.advance_left]
      exact Nat.sub_pos_of_lt (hi y)
    exact ((h.scope p).forward hs' hz).pack
  have ht : AtState s (fun x => step x (S x).left) := AtState.unpack hc
  refine (h.finish ht (fun x => by simp [step,Cursor.advance_left])).congr ?_
  exact fun x => Cursor.advance_answer .. 

end Streams
end BSV2.Appendix.Gen
