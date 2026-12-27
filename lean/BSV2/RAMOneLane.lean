import BSV2.RAMBroadcast

/-! Replacing a single slot in the one-hot word toggles the old
and new position. The two toggles cancel when the values agree. -/
namespace BSV2.RAM.Planes
variable {b L z : ℕ} [NeZero b] {v : V b L}

def hot (i : Fin L) (a : ZMod b) := 2^(a.val*L+i.val)

theorem hot_lt (i : Fin L) (a : ZMod b) : hot i a < 2^(b*L) := by
  have h := Nat.mul_le_mul_right L (show a.val+1 ≤ b from ZMod.val_lt a)
  rw [Nat.succ_mul] at h
  exact Nat.pow_lt_pow_right (by decide) ((Nat.add_lt_add_left i.isLt _).trans_le h)

theorem hot_bit (i j : Fin L) (a c : ZMod b) :
    (hot i a).testBit (c.val*L+j.val) = decide (i=j ∧ a=c) := by
  rw [hot,Nat.testBit_two_pow]
  congr 1
  apply propext
  constructor
  · intro e
    have e' : i=j := Fin.ext (by
      simpa only [Nat.add_comm (_*L),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt,
        Nat.mod_eq_of_lt j.isLt] using congrArg (·%L) e)
    subst j
    exact ⟨rfl,ZMod.val_injective b (Nat.eq_of_mul_eq_mul_right (lt_of_le_of_lt
      (Nat.zero_le _) i.isLt) (Nat.add_right_cancel e))⟩
  · rintro ⟨rfl,rfl⟩; rfl

def replace (z : ℕ) (i : Fin L) (a c : ZMod b) := z ^^^ hot i a ^^^ hot i c

theorem Rep.replace (h : Rep v z) (i : Fin L) (c : ZMod b) :
    Rep (Function.update v i c) (Planes.replace z i (v i) c) := by
  refine ⟨Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h.1 (hot_lt ..)) (hot_lt ..),?_⟩
  intro a j
  simp only [Planes.replace,Nat.testBit_xor,hot_bit]
  by_cases hj : i=j
  · subst j
    have e : z.testBit (a.val*L+i.val) = decide (v i = a) := by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,h.2]
    simp [e]
  · simp [hj,Function.update_of_ne (Ne.symm hj),h.2]

end BSV2.RAM.Planes
