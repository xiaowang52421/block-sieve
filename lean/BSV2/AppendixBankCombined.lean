import BSV2.AppendixBankBuild

/-!
Joint cost for every prime-power component. The time covers the
entire command, including the cap computation and all register moves.
The result allows any fixed additional power of the height.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
variable {S c : ℕ} (D : Suite A) (M : ∀ q, Component A q)
open Cost Supply Filter

theorem area_small (h : Large n S) (hb : b+1 ≤ H n) (he : 16+a ≤ ell n) :
    area b n S * H n^a ≤ S := by
  apply absorb (e:=16) _ he
  exact (Nat.mul_le_mul hb h.size_le).trans_eq (by rw [mul_left_comm,← pow_succ'])

theorem list_cost (hs : ∀ q, (setupCost D (M q) n S + wordsUsed n S)*H n^a ≤ S)
    (qs : List (Part b)) :
    (qs.map (fun q => setupCost D (M q) n S)).sum*H n^a ≤ qs.length*S := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have h := (Nat.mul_le_mul_right (H n^a) (Nat.le_add_right _ _)).trans (hs q)
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,Nat.succ_mul,add_comm _ S]
    exact Nat.add_le_add h ih

theorem list_formula (qs : List (Part b)) :
    listTime D M n S qs = 1+(qs.map (fun q => setupCost D (M q) n S)).sum+10*qs.length := by
  induction qs with
  | nil => simp [listTime]
  | cons q qs ih =>
    simp only [listTime,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem whole_small (h : Large n S) (hl : D.parts.length ≤ H n) (ha : a+4 ≤ ell n)
    (hs : ∀ q, (setupCost D (M q) n S + wordsUsed n S)*H n^(a+2) ≤ S) :
    buildTime D M n S*H n^a ≤ S := by
  have ht := h.top_le
  have hh := h.height
  have h₁ : 8*topWidth (ell n) S+78+10*D.parts.length ≤ H n^2 := by nlinarith
  have h₂ : (8*topWidth (ell n) S+78+10*D.parts.length)*H n^(a+2) ≤ S := by
    refine (Nat.mul_le_mul_right _ h₁).trans ?_
    rw [← pow_add,show 2+(a+2)=a+4 by omega]
    exact (power_le_padding ha).trans h.padded
  have h₃ := list_cost D M hs D.parts
  have h₄ : D.parts.length+1 ≤ H n^2 := by nlinarith
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n:=2) (H_pos n))
  rw [mul_assoc,← pow_add,buildTime,list_formula]
  have e : ∀ x : ℕ, 8*topWidth (ell n) S+77+(1+x+10*D.parts.length) =
      x+(8*topWidth (ell n) S+78+10*D.parts.length) := by intro x;omega
  rw [e,add_mul,mul_comm S]
  exact (Nat.add_le_add h₃ h₂).trans ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ h₄))

theorem combined (a : ℕ) :
    ∀ᶠ n in atTop, ∀ S, Resolution n S →
      Large n S ∧ buildTime D M n S*H n^a ≤ S ∧ area b n S*H n^a ≤ S := by
  filter_upwards [large_eventually,all_cost D M (a+2),
    ell_to_top.eventually (eventually_ge_atTop (16+a)),
    H_to_top.eventually (eventually_ge_atTop (b+1+D.parts.length))] with n hl hc he hh
  intro S hs
  have h := hl S hs
  exact ⟨h,whole_small D M h (by omega) (by omega) (fun q => hc q S h),
    area_small h (by omega) he⟩

end BSV2.Appendix.Gen.Emit.Bank
