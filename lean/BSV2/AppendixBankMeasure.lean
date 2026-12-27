import BSV2.AppendixBankRange

/-! Height powers in the setup cost can be absorbed to arbitrary
fixed order by the common padding. The selected exponent and the
number of later uses of a table do not enter this bound. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
variable (D : Suite A) (C : Component A q)
open Cost Supply Filter
variable {S : ℕ}

structure Large (n S : ℕ) : Prop where
  scale : Resolution n S
  padded : padding n ≤ S
  height : 100 ≤ H n
  low : 2 ≤ ell n
  high : ell n ≤ H n

theorem large_eventually : ∀ᶠ n in atTop, ∀ S, Resolution n S → Large n S := by
  filter_upwards [limit_eventually,H_to_top.eventually (eventually_ge_atTop 100),
    ell_to_top.eventually (eventually_ge_atTop 2),ell_absorb_nat 1 1] with n hp hh hl hu
  exact fun S hs => ⟨hs,hp S hs,hh,hl,by simpa using hu⟩

namespace Large
variable (h : Large n S)
include h

theorem positive : 0 < n :=
  Nat.sqrt_pos.mp ((by decide : 0<32).trans_le (h.scale.1.trans h.scale.2.1))

theorem H_le : H n ≤ n := (height_le h.positive).trans (Nat.sqrt_le_self _)

theorem ell_le : ell n ≤ n := h.high.trans h.H_le

theorem S_le : S ≤ n := h.scale.2.1.trans (Nat.sqrt_le_self _)

theorem limit_pos : 0 < limit (ell n) S := Nat.div_pos h.padded (by positivity)

omit h in
theorem limit_le (n S : ℕ) : limit (ell n) S ≤ S := Nat.div_le_self _ _

theorem top_le : topWidth (ell n) S+1 ≤ H n :=
  Nat.succ_le_succ (Nat.log_mono_right ((limit_le n S).trans h.scale.2.1))

theorem pow_le : 2^topWidth (ell n) S ≤ limit (ell n) S :=
  Nat.pow_log_le_self _ h.limit_pos.ne'

theorem size_le : size (ell n) (topWidth (ell n) S) ≤ limit (ell n) S*H n^15 :=
  height_size h.high h.top_le h.height h.pow_le

end Large

abbrev wordsUsed (n S : ℕ) := size (ell n) (topWidth (ell n) S)

def setupCost (n S : ℕ) := time D C (ell n) (topWidth (ell n) S)

theorem setup_law (a : ℕ) :
    ∀ᶠ n in atTop, ∀ S, Large n S →
      (setupCost D C n S + wordsUsed n S) * H n^a ≤ S := by
  obtain ⟨e,he⟩ := D.certificate_polynomial q
  let g := degree C.degree e+1
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop (g+1+a))] with n hn
  intro S h
  have ht : setupCost D C n S ≤ limit (ell n) S*H n^g :=
    height_time D C h.high h.top_le h.height h.pow_le
      ((he _ h.low).trans (Nat.pow_le_pow_left h.high _))
  have hw : wordsUsed n S ≤ limit (ell n) S*H n^g := h.size_le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (H_pos n) (by unfold g degree;omega)))
  apply absorb _ hn
  refine (Nat.add_le_add ht hw).trans ?_
  rw [pow_succ (H n) g,← mul_assoc,← mul_two]
  exact Nat.mul_le_mul_left _ ((by decide : 2≤100).trans h.height)

theorem all_cost (M : ∀ q, Component A q) (a : ℕ) :
    ∀ᶠ n in atTop, ∀ q, ∀ S, Large n S →
      (setupCost D (M q) n S + wordsUsed n S) * H n^a ≤ S :=
  eventually_all.mpr (fun q => setup_law D (M q) a)

end BSV2.Appendix.Gen.Emit.Bank
