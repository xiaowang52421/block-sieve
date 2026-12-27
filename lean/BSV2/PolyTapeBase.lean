import BSV2.AppendixProductSchedule

/-! A rectangular circuit for short multiplication. Each linear row is an accumulator of six weighted references to the previous layer. Source addresses outside the current width denote zero. -/
namespace BSV2.Appendix.Product.Tape
open Finset ShortCost
variable {R : Type} [CommRing R] {U W q u l n c A k w i d : ℕ}
  {x y : ℕ → R} {X Y : Grid R}

structure Tap (R : Type) where
  coeff : R
  src : ℕ

abbrev Layer (R : Type) := ℕ → ℕ → Tap R

def Tap.eval (t : Tap R) (W : ℕ) (x : ℕ → R) :=
  t.coeff * (if t.src < W then x t.src else 0)

def act (W : ℕ) (L : Layer R) (x : ℕ → R) (o : ℕ) :=
  ∑ j ∈ range 6, (L o j).eval W x

def blank : Tap R := ⟨0,0⟩
def wire (a : ℕ) : Tap R := ⟨1,a⟩

def copy : Layer R := fun o j => if j=0 then wire o else blank

def Holds (W q u : ℕ) (x : ℕ → R) (X : Grid R) : Prop :=
  ∀ p < q, ∀ d < u, p*u+d < W ∧ x (p*u+d) = X p d

theorem addr_lt {p : ℕ} (h : q*u ≤ W) (hp : p < q) (hd : d < u) : p*u+d < W := by
  have hh := Nat.mul_le_mul_right u hp
  rw [Nat.succ_mul] at hh
  omega

@[simp] theorem blank_eval (W : ℕ) (x : ℕ → R) : (blank : Tap R).eval W x = 0 := by
  simp [Tap.eval,blank]

theorem Holds.eval {p : ℕ} (h : Holds W q u x X) (a : R) (hp : p < q) (hd : d < u) :
    (Tap.mk a (p*u+d)).eval W x = a * X p d := by
  simp only [Tap.eval,ite_eq_left (h p hp d hd).1,(h p hp d hd).2]

theorem Holds.wire {p : ℕ} (h : Holds W q u x X) (hp : p < q) (hd : d < u) :
    (Tape.wire (p*u+d)).eval W x = X p d := by
  rw [Tape.wire, h.eval _ hp hd, one_mul]

theorem Holds.copy (h : Holds W q u x X) : Holds W q u (act W Tape.copy x) X := by
  intro p hp d hd
  refine ⟨(h p hp d hd).1,?_⟩
  simp only [act,Tape.copy]
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simpa only [↓reduceIte] using h.wire hp hd
  · intro j _ hj
    rw [ite_eq_right hj,blank_eval]

theorem act_six (W : ℕ) (L : Layer R) (x : ℕ → R) (o : ℕ) :
    act W L x o = (L o 0).eval W x + (L o 1).eval W x +
      (L o 2).eval W x + (L o 3).eval W x + (L o 4).eval W x + (L o 5).eval W x := by
  simp only [act,sum_range_succ,range_zero,sum_empty,zero_add]

end BSV2.Appendix.Product.Tape
