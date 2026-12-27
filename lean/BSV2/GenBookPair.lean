import BSV2.GenLookup

/-! Concatenation and mixed-radix products of short axes. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}

namespace Book

def sum (D : Book Γ I) (U : Book Γ J) : Book Γ (fun x => I x ⊕ J x) :=
  ⟨fun x => D.size x+U.size x,fun x =>
    (Equiv.sumCongr (D.key x) (U.key x)).trans finSumFinEquiv,
    D.count.add U.count,D.short.add U.short⟩

def prod (D : Book Γ I) (U : Book Γ J) : Book Γ (fun x => I x × J x) :=
  ⟨fun x => D.size x*U.size x,fun x =>
    (Equiv.prodCongr (D.key x) (U.key x)).trans finProdFinEquiv,
    D.count.mul U.count,D.short.mul U.short⟩

variable {D : Book Γ I} {U : Book Γ J} {i : ∀ x, I x} {j : ∀ x, J x}
  {a : ∀ x, I x ⊕ J x} {v : ∀ x, I x × J x}

theorem Known.inl (h : D.Known i) (U : Book Γ J) :
    (D.sum U).Known (fun x => Sum.inl (i x)) := h

theorem Known.inr (h : U.Known j) (D : Book Γ I) :
    (D.sum U).Known (fun x => Sum.inr (j x)) := D.count.add h.calc

theorem Known.left (h : (D.sum U).Known a) (he : ∀ x, a x=Sum.inl (i x)) :
    D.Known i := h.congr he

theorem Known.right (h : (D.sum U).Known a) (he : ∀ x, a x=Sum.inr (j x)) :
    U.Known j := by
  apply ((h.congr he).calc.sub D.count).congr
  intro x
  exact Nat.add_sub_cancel_left _ _

theorem Known.isLeft (h : (D.sum U).Known a) :
    Detect Γ (fun x => ∃ i, a x=Sum.inl i) := by
  apply (h.calc.less D.count).congr
  intro x
  cases a x with
  | inl i => exact iff_of_true (D.num_lt x i) ⟨i,rfl⟩
  | inr j => exact iff_of_false (not_lt.mpr (Nat.le_add_right _ _)) (by simp)

theorem Known.pair (hi : D.Known i) (hj : U.Known j) :
    (D.prod U).Known (fun x => (i x,j x)) := hj.calc.add (U.count.mul hi.calc)

theorem Known.fst (h : (D.prod U).Known v) : D.Known (fun x => (v x).1) := by
  have h₂ (x : A) := U.num_lt x (v x).2
  apply (h.calc.quot U.count (fun x => Nat.zero_lt_of_lt (h₂ x))).congr
  intro x
  change (U.num x (v x).2+U.size x*D.num x (v x).1)/U.size x=_
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (h₂ x)),Nat.div_eq_of_lt (h₂ x),Nat.zero_add]

theorem Known.snd (h : (D.prod U).Known v) : U.Known (fun x => (v x).2) := by
  have h₂ (x : A) := U.num_lt x (v x).2
  apply (h.calc.rem U.count (fun x => Nat.zero_lt_of_lt (h₂ x))).congr
  intro x
  exact (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt (h₂ x))

end Book

end BSV2.RAM.Gen
