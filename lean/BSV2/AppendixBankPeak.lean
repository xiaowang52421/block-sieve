import BSV2.AppendixBankMeasure

/-! A single logarithmic word size for generation. The argument c
allows an arbitrary polynomial bound on the starting address.
No address appears in the clock. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
variable (D : Suite A) (C : Component A q)
open Cost Supply Filter Finset
variable {S c : ℕ}

def wordPower (M : ∀ q, Component A q) (c : ℕ) :=
  (c+5)*(univ.sup (fun q => (M q).degree)+1)

theorem add_room (ht : t ≤ (n+2)^c) (hw : d ≤ n) : t+d+2 ≤ (n+2)^(c+2) := by
  have h : 1 ≤ (n+2)^c := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  calc
    _ ≤ (n+2)^c+(n+2) := by omega
    _ ≤ (n+2)^c * (1+(n+2)) := by rw [mul_add,mul_one];nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

theorem peak_size (h : Large n S) (ht : t ≤ (n+2)^c) (hw : wordsUsed n S ≤ n)
    (d : ℕ) :
    ceiling t (ell n) (topWidth (ell n) S) d ≤ (n+2)^((c+5)*d) := by
  have hu := h.ell_le
  have hk := h.top_le.trans h.H_le
  have hN := h.pow_le.trans ((Large.limit_le n S).trans h.S_le)
  have hv : ell n+topWidth (ell n) S+2 ≤ (n+2)^2 := by nlinarith
  rw [ceiling,pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  refine (Nat.mul_le_mul (Nat.mul_le_mul (add_room ht hw) hv)
    (show 2^topWidth (ell n) S ≤ n+2 by omega)).trans_eq ?_
  rw [← pow_add,← pow_succ]

theorem wordPower_ge (M : ∀ q, Component A q) (c : ℕ) : c+5 ≤ wordPower M c :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem wordPower_part (M : ∀ q, Component A q) (c : ℕ) (q : Part b) :
    (c+5)*(M q).degree ≤ wordPower M c :=
  Nat.mul_le_mul_left _ (Nat.le_succ_of_le (le_sup (f:=fun q => (M q).degree) (mem_univ q)))

theorem peak_ok (M : ∀ q, Component A q) (q : Part b) (h : Large n S)
    (ht : t ≤ (n+2)^c) (hw : wordsUsed n S ≤ n) (hb : (n+2)^wordPower M c ≤ B) :
    Enough (M q) B t (ell n) (limit (ell n) S) ∧ room (ell n) ≤ B ∧ (n+2)^3 ≤ B := by
  have hd := wordPower_ge M c
  have hh : (n+2)^3 ≤ B :=
    (Nat.pow_le_pow_right (by omega) (show 3 ≤ wordPower M c by omega)).trans hb
  have hu := (Large.limit_le n S).trans h.S_le
  have hk := (add_room ht hw).trans ((Nat.pow_le_pow_right (by omega)
    (show c+2 ≤ wordPower M c by omega)).trans hb)
  have hg := (peak_size h ht hw (M q).degree).trans ((Nat.pow_le_pow_right (by omega)
    (wordPower_part M c q)).trans hb)
  have hr : room (ell n) ≤ B := (Nat.pow_le_pow_left
    (Nat.add_le_add_right h.ell_le 2) 2).trans ((Nat.pow_le_pow_right (by omega)
      (by decide : 2≤3)).trans hh)
  have hn := (scale_small hh).2.1
  refine ⟨⟨h.limit_pos,by omega,?_,hg⟩,hr,hh⟩
  exact (Nat.le_add_right ..).trans hk

end BSV2.Appendix.Gen.Emit.Bank
