import BSV2.AppendixFiniteWidths

/-! Every concrete basis test reduces to arithmetic on a parsed tape.
The same proof includes enumeration of all input and output coordinates. -/
namespace BSV2.Appendix.Gen
open RAM Matrix
variable {K X Y : Type} [CommRing K] [DecidableEq K] {s : X → Mem}
  {t : Y → Mem} {f : Y → X} {D J : X → Type} [∀ x, Fintype (D x)]
  [∀ x, DecidableEq (D x)] {l q : ℕ} [NeZero l] {n d : X → ℕ}
  {r : K ≃ Fin q} {a : ∀ x, D x ≃ Fin (Fintype.card (D x))}
  {e : ∀ x, J x ≃ Fin (n x)} {P : ∀ x, Script K (D x) l (J x) (J x)}

structure Tape (s : X → Mem) (r : K ≃ Fin q)
    (a : ∀ x, D x ≃ Fin (Fintype.card (D x)))
    (e : ∀ x, J x ≃ Fin (n x)) (P : ∀ x, Script K (D x) l (J x) (J x)) where
  size : X → ℕ
  key : ∀ x, Fin (tapeWidth q (Fintype.card (D x)) l (n x) (n x) (size x))
  decoded : ∀ x, parseScript l r (a x) (e x) (size x) (e x) (key x)=some (P x)
  alphabet : Can s (fun x => Fintype.card (D x))
  rows : Can s n
  steps : Can s size
  number : Can s (fun x => (key x).val)

namespace Tape
variable (H : Tape s r a e P)

def scope (p : Access s t f) :
    Tape t r (fun y => a (f y)) (fun y => e (f y)) (fun y => P (f y)) where
  size y := H.size (f y)
  key y := H.key (f y)
  decoded y := H.decoded (f y)
  alphabet := H.alphabet.scope p
  rows := H.rows.scope p
  steps := H.steps.scope p
  number := H.number.scope p

include H

theorem calls : Can s (fun x => (P x).calls) := by
  have h := counter_streams (l:=l) r a e H.alphabet H.rows
  have hp := h.success e H.rows H.steps H.number H.decoded (fun _ => (0:ℕ)) (.const 0)
  exact hp.congr (fun x => (counter_run (P x) 0).trans (zero_add _))

variable [∀ x, DecidableEq (J x)]

theorem impulse_given {j : ∀ x, J x} {z : ∀ x, Columns (d x) (D x)}
    (hd : Can s d) (hj : Given s e j)
    (hz : Given s (fun x => rowOrder (a x) (d x)) z) :
    Packed s r a d e (fun x => impulse K (j x) (z x)) := by
  apply Packed.build H.rows H.alphabet hd
  intro Y t f p i y hi hy
  exact Known.choose ((hi.equal (hj.scope p)).and (hy.equal (hz.scope p))) (.const 1) (.const 0)

variable [Fintype K]

theorem run (F : Phase K l) {i j : ∀ x, J x} {y z : ∀ x, Columns (d x) (D x)}
    (hd : Can s d) (hi : Given s e i) (hj : Given s e j)
    (hy : Given s (fun x => rowOrder (a x) (d x)) y)
    (hz : Given s (fun x => rowOrder (a x) (d x)) z) :
    Known s r (fun x => (P x).run F (d x) (impulse K (j x) (z x)) (i x) (y x)) :=
  known_run F H.alphabet H.rows H.rows hd H.steps H.number H.decoded hi hy
    (H.impulse_given hd hj hz)

variable [∀ x, Fintype (J x)]

theorem tests (F : Phase K l) {M : ∀ x, Matrix (D x) (D x) K}
    (hm : Entries s r a M) : Check s (fun x => Tests F (P x) (M x)) := by
  have hc := ((H.alphabet.mul H.alphabet).mul (.const (periodCap (Fintype.card K)))).add (.const 1)
  refine Check.congr (P:=fun x => BasisChecks F (P x) (M x)) ?_
    (fun _ => (check_equiv ..).symm)
  unfold BasisChecks
  apply Check.all hc
  intro Y t f p d hd _
  have h := H.scope p
  have hv := h.alphabet.pow hd
  let u := fun y => rowOrder (a (f y)) (d y)
  apply Check.forallCode h.rows (fun y => e (f y))
  intro Z v g pg i hi
  apply Check.forallCode (h.rows.scope pg) (fun y => e (f (g y)))
  intro U w m pm j hj
  let b := pg.trans pm
  apply Check.forallCode (hv.scope b) (fun y => u (g (m y)))
  intro V z l' pl y hy
  apply Check.forallCode (hv.scope (b.trans pl)) (fun i => u (g (m (l' i))))
  intro W r' k pk x hx
  let q := pl.trans pk
  let c := b.trans q
  have hi' := hi.scope (pm.trans q)
  have hj' := hj.scope q
  have ht := (h.scope c).run F (hd.scope c) hi' hj' (hy.scope pk) hx
  have hz := ((hm.scope p).tensor h.alphabet hd) c (hy.scope pk) hx
  exact ht.equal (Known.choose (hj'.equal hi') hz (.const 0))

end Tape
end BSV2.Appendix.Gen
