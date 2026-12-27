import BSV2.AppendixEntryCode

/-! A packed array stores all live row vectors of one finite test.
Its changing row count is part of the cursor. -/
namespace BSV2.Appendix.Gen
open RAM
variable {K X : Type} {D I : X → Type} {s : X → Mem}
  {n m d : X → ℕ} {q : ℕ} {r : K ≃ Fin q}
  {a : ∀ x, D x ≃ Fin (m x)} {e : ∀ x, I x ≃ Fin (n x)}

def rowOrder {D : Type} {m : ℕ} (a : D ≃ Fin m) (d : ℕ) :
    Columns d D ≃ Fin (m^d) := funCode (Equiv.refl _) a

def rowsCode {D I : Type} {n m : ℕ} (r : K ≃ Fin q) (a : D ≃ Fin m)
    (d : ℕ) (e : I ≃ Fin n) :
    RowsAt K D I d ≃ Fin ((q^(m^d))^n) :=
  funCode e (funCode (rowOrder a d) r)

def Packed (s : X → Mem) (r : K ≃ Fin q) (a : ∀ x, D x ≃ Fin (m x))
    (d : X → ℕ) (e : ∀ x, I x ≃ Fin (n x)) (w : ∀ x, RowsAt K (D x) (I x) (d x)) :=
  Given s (fun x => rowsCode r (a x) (d x) (e x)) w

namespace Packed
variable {w : ∀ x, RowsAt K (D x) (I x) (d x)}
  {z : ∀ x, Columns (d x) (D x)}

theorem scope (hw : Packed s r a d e w) {Y : Type} {t : Y → Mem} {f : Y → X}
    (p : Access s t f) :
    Packed t r (fun y => a (f y)) (fun y => d (f y)) (fun y => e (f y)) (fun y => w (f y)) :=
  Given.scope hw p

theorem get {i : ∀ x, I x} (hw : Packed s r a d e w) (hm : Can s m) (hd : Can s d)
    (hi : Given s e i) (hz : Given s (fun x => rowOrder (a x) (d x)) z) :
    Known s r (fun x => w x (i x) (z x)) := by
  have h : Given s (fun x => funCode (e x) (funCode (rowOrder (a x) (d x)) r)) w := hw
  exact (h.atArg hi ((Can.const q).pow (hm.pow hd))).atArg hz (.const q)

theorem take [CommRing K] {o : ∀ x, Option (I x)}
    (hw : Packed s r a d e w) (hm : Can s m) (hd : Can s d)
    (ho : Given s (fun x => optCode (e x)) o)
    (hz : Given s (fun x => rowOrder (a x) (d x)) z) :
    Known s r (fun x => takeRow (w x) (o x) (z x)) := by
  refine ho.eqNone.casesOn (a:=fun x => (r (takeRow (w x) (o x) (z x))).val) ?_ ?_
  · intro Y t f p he
    exact (Can.const (r 0).val).congr (fun y => by rw [he];rfl)
  · intro Y t f p he
    have h := (hw.scope p).get (hm.scope p) (hd.scope p) ((ho.scope p).the he) (hz.scope p)
    refine h.num.congr ?_
    intro y
    have hh := Option.some_get (Option.isSome_iff_ne_none.mpr (he y))
    exact congrArg (fun u => (r (takeRow (w (f y)) u (z (f y)))).val) hh

theorem build (hn : Can s n) (hm : Can s m) (hd : Can s d)
    (h : ∀ {Y : Type} {t : Y → Mem} {f : Y → X}, Access s t f →
      ∀ {i : ∀ y, I (f y)} {z : ∀ y, Columns (d (f y)) (D (f y))},
      Given t (fun y => e (f y)) i → Given t (fun y => rowOrder (a (f y)) (d (f y))) z →
      Known t r (fun y => w (f y) (i y) (z y))) :
    Packed s r a d e w := by
  refine Given.build (c:=e) (d:=fun x => funCode (rowOrder (a x) (d x)) r)
    hn ((Can.const q).pow (hm.pow hd)) w ?_
  intro Y t f p i hi
  refine Given.build (c:=fun y => rowOrder (a (f y)) (d (f y))) (d:=fun _ => r)
    ((hm.pow hd).scope p) (.const q) (fun y => w (f y) (i y)) ?_
  intro Z u g p' z hz
  exact h (p.trans p') (hi.scope p') hz

end Packed
end BSV2.Appendix.Gen
