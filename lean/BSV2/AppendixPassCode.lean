import BSV2.AppendixGateCode

/-! Run the verification interpreter on one input and read a single
output. The statement is uniform over the row types and alphabet size. -/
namespace BSV2.Appendix.Gen
open RAM
variable {K : Type} [CommRing K] {l q : ℕ} {r : K ≃ Fin q}

def pass {D O : Type} [Fintype D] (r : K ≃ Fin q) (F : Phase K l)
    (a : D ≃ Fin (Fintype.card D)) (d : ℕ) (i : O) (y : Columns d D) :
    Driver K D l O where
  Data I := RowsAt K D I d
  encode e u := (rowsCode r a d e u).val
  step g u := next F d g u
  finish z u := (r (takeRow u (z i) y)).val

theorem pass_run {D I O : Type} [Fintype D] (r : K ≃ Fin q) (F : Phase K l)
    (a : D ≃ Fin (Fintype.card D)) (d : ℕ) (i : O) (y : Columns d D)
    (P : Script K D l I O) (u : RowsAt K D I d) :
    (pass r F a d i y).run P u = (r (P.run F d u i y)).val := by
  induction P with
  | done => rfl
  | put g P ih => exact ih _ (next F d g u)

variable [Fintype K] [NeZero l] {X : Type} {s : X → Mem} {D O I : X → Type}
  [∀ x, Fintype (D x)] {o d n b : X → ℕ}
  {a : ∀ x, D x ≃ Fin (Fintype.card (D x))} {w : ∀ x, O x ≃ Fin (o x)}
  {e : ∀ x, I x ≃ Fin (n x)} {i : ∀ x, O x} {y : ∀ x, Columns (d x) (D x)}

theorem pass_streams (r : K ≃ Fin q) (F : Phase K l)
    (hm : Can s (fun x => Fintype.card (D x))) (ho : Can s o) (hd : Can s d)
    (hi : Given s w i) (hy : Given s (fun x => rowOrder (a x) (d x)) y) :
    Streams s r a w (fun x => pass r F (a x) (d x) (i x) (y x)) where
  alphabet := hm
  outSize := ho
  update := by
    intro Y t f p I n e g u hn hg hu
    exact hg.next (u:=u) F (hm.scope p) (hd.scope p) hn hu
  read := by
    intro Y t f p I n e z u hn hz hu
    have ht := hz.atArg (hi.scope p) (hn.add (.const 1))
    have hp : Packed t r (fun y => a (f y)) (fun y => d (f y)) e u := hu
    exact (hp.take (hm.scope p) (hd.scope p) ht (hy.scope p)).num

variable [DecidableEq K] [∀ x, DecidableEq (D x)]
  {k : ∀ x, Fin (tapeWidth q (Fintype.card (D x)) l (n x) (o x) (b x))}
  {P : ∀ x, Script K (D x) l (I x) (O x)}
  {u : ∀ x, RowsAt K (D x) (I x) (d x)}

theorem known_run (F : Phase K l) (hm : Can s (fun x => Fintype.card (D x)))
    (ho : Can s o) (hn : Can s n) (hd : Can s d)
    (hb : Can s b) (hk : Can s (fun x => (k x).val))
    (he : ∀ x, parseScript l r (a x) (w x) (b x) (e x) (k x)=some (P x))
    (hi : Given s w i) (hy : Given s (fun x => rowOrder (a x) (d x)) y)
    (hu : Packed s r a d e u) :
    Known s r (fun x => (P x).run F (d x) (u x) (i x) (y x)) := by
  have h := pass_streams r F hm ho hd hi hy
  exact (h.success e hn hb hk he u hu).congr (fun x => pass_run ..)

end BSV2.Appendix.Gen
