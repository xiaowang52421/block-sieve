import BSV2.AppendixQuickDigits

/-!
Saturate mixed-radix widths before constructing them. For an operand
strictly below the cap this preserves a quotient and a remainder, even
when the true denominator is too large to fit in memory.
-/
namespace BSV2.Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {a b k z : X → ℕ}

structure Brief (Γ : Frame X) (a : X → ℕ) : Prop where
  num : Quick Γ a
  short : Short Γ a

namespace Brief

theorem scope (h : Brief Γ a) (p : View Γ Δ f) : Brief Δ (fun y => a (f y)) :=
  ⟨h.num.scope p,p.short h.short⟩

theorem congr (h : Brief Γ a) (he : ∀ x, a x=b x) : Brief Γ b :=
  (funext he : a=b) ▸ h

theorem const (k : ℕ) : Brief Γ (fun _ => k) := ⟨.const k,.const k⟩

theorem add (h : Brief Γ a) (hb : Brief Γ b) : Brief Γ (fun x => a x + b x) :=
  ⟨h.num.add hb.num,h.short.add hb.short⟩

theorem mul (h : Brief Γ a) (hb : Brief Γ b) : Brief Γ (fun x => a x * b x) :=
  ⟨h.num.mul hb.num,h.short.mul hb.short⟩

theorem sub (h : Brief Γ a) (hb : Quick Γ b) : Brief Γ (fun x => a x - b x) :=
  ⟨h.num.sub hb,h.short.mono fun _ => Nat.sub_le _ _⟩

theorem div (h : Brief Γ a) (hb : Quick Γ b) : Brief Γ (fun x => a x / b x) :=
  ⟨h.num.div hb,h.short.mono fun _ => Nat.div_le_self _ _⟩

theorem mod (h : Brief Γ a) (hb : Quick Γ b) : Brief Γ (fun x => a x % b x) :=
  ⟨h.num.mod hb,h.short.mono fun _ => Nat.mod_le _ _⟩

theorem unpair (h : Brief Γ z) :
    Brief Γ (fun x => (z x).unpair.1) ∧ Brief Γ (fun x => (z x).unpair.2) :=
  ⟨⟨(h.num.unpair h.short).1,h.short.mono fun _ => Nat.unpair_left_le _⟩,
    ⟨(h.num.unpair h.short).2,h.short.mono fun _ => Nat.unpair_right_le _⟩⟩

theorem header (h : Brief Γ z) :
    Brief Γ (fun x => (fields (z x)).1) ∧ Brief Γ (fun x => (fields (z x)).2.1) ∧
      Brief Γ (fun x => (fields (z x)).2.2.1) ∧ Brief Γ (fun x => (fields (z x)).2.2.2) :=
  ⟨h.unpair.1,h.unpair.2.unpair.1,h.unpair.2.unpair.2.unpair.1,h.unpair.2.unpair.2.unpair.2⟩

end Brief

def Clipped (Γ : Frame X) (z a : X → ℕ) := Quick Γ (fun x => min (z x) (a x))

theorem Quick.clip (hz : Quick Γ z) (ha : Quick Γ a) : Clipped Γ z a := hz.min ha

namespace Clipped

theorem num (h : Clipped Γ z a) : Quick Γ (fun x => min (z x) (a x)) := h

theorem scope (h : Clipped Γ z a) (p : View Γ Δ f) :
    Clipped Δ (fun y => z (f y)) (fun y => a (f y)) := h.num.scope p

theorem congr (h : Clipped Γ z a) (he : ∀ x, a x=b x) : Clipped Γ z b :=
  (funext he : a=b) ▸ h

theorem add (h : Clipped Γ z a) (hb : Clipped Γ z b) (hz : Quick Γ z) :
    Clipped Γ z (fun x => a x + b x) :=
  (hz.min (h.num.add hb.num)).congr (fun _ => by dsimp only;omega)

private theorem clipped_mul (v x y : ℕ) :
    min v (min v x * min v y) = min v (x*y) := by
  rcases x.eq_zero_or_pos with rfl|hx
  · simp
  rcases y.eq_zero_or_pos with rfl|hy
  · simp
  rcases le_total x v with h|h
  · rw [min_eq_right h]
    rcases le_total y v with he|he
    · rw [min_eq_right he]
    rw [min_eq_left he,min_eq_left (Nat.le_mul_of_pos_left v hx),
      min_eq_left (he.trans (Nat.le_mul_of_pos_left y hx))]
  rw [min_eq_left h,min_eq_left (h.trans (Nat.le_mul_of_pos_right x hy))]
  rcases v.eq_zero_or_pos with rfl|hv
  · simp
  exact min_eq_left (Nat.le_mul_of_pos_right v (lt_min hv hy))

theorem mul (h : Clipped Γ z a) (hb : Clipped Γ z b) (hz : Quick Γ z) :
    Clipped Γ z (fun x => a x * b x) :=
  (hz.min (h.num.mul hb.num)).congr (fun _ => clipped_mul ..)

theorem pow (h : Clipped Γ z a) (hk : Brief Γ k) (hz : Quick Γ z) :
    Clipped Γ z (fun x => a x ^ k x) := by
  refine hk.num.fold hk.short (fun x i => min (z x) (a x ^ i))
    ⟨_,hz.wide, fun _ _ _ => min_le_left _ _⟩
    ((hz.min (.const 1)).congr (by simp)) ?_
  intro Y Δ g p i _ _ hc
  have h' : Clipped Δ (fun y => z (g y)) (fun y => a (g y)^i y) := hc
  exact (h'.mul (h.scope p) (hz.scope p)).congr (fun _ => (pow_succ _ _).symm)

theorem div (h : Clipped Γ z b) (ha : Quick Γ a) (hz : ∀ x, a x < z x) :
    Quick Γ (fun x => a x / b x) := by
  refine (ha.div h.num).congr ?_
  intro x
  rcases le_total (b x) (z x) with he|he
  · rw [min_eq_right he]
  rw [min_eq_left he,Nat.div_eq_of_lt (hz x),Nat.div_eq_of_lt ((hz x).trans_le he)]

theorem mod (h : Clipped Γ z b) (ha : Quick Γ a) (hz : ∀ x, a x < z x) :
    Quick Γ (fun x => a x % b x) := by
  refine (ha.mod h.num).congr ?_
  intro x
  rcases le_total (b x) (z x) with he|he
  · rw [min_eq_right he]
  rw [min_eq_left he,Nat.mod_eq_of_lt (hz x),Nat.mod_eq_of_lt ((hz x).trans_le he)]

theorem less (h : Clipped Γ z b) (ha : Quick Γ a) (hz : ∀ x, a x < z x) :
    Test Γ (fun x => a x < b x) :=
  (ha.less h.num).congr (fun x => by have := hz x;omega)

theorem nth (h : Clipped Γ z b) (ha : Quick Γ a) (hz : ∀ x, a x < z x)
    (hi : Brief Γ k) (hc : Quick Γ z) :
    Quick Γ (fun x => Gen.nth (b x) (a x) (k x)) :=
  h.mod ((h.pow hi hc).div ha hz) (fun x => (Nat.div_le_self _ _).trans_lt (hz x))

end Clipped
end BSV2.Appendix.Gen.Emit
