import BSV2.LunaSpacePolyListBase

/-! Addresses in the serialized rectangular plan. -/
namespace BSV2.Appendix.Product.Tape
variable {R : Type} {b : ℕ}

theorem divmod_row {a d c : ℕ} (hd : d < c) :
    (a*c+d)/c = a ∧ (a*c+d)%c = d := by
  have hc : 0<c := Nat.zero_lt_of_lt hd
  constructor
  · rw [Nat.mul_comm a c, Nat.mul_add_div hc, Nat.div_eq_of_lt hd, Nat.add_zero]
  · rw [Nat.mul_comm a c, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

namespace Plan

def layerAddr (P : Plan R) (i o j e : ℕ) :=
  2 + (((i*P.width+o)*6+j)*2+e)

def pairAddr (P : Plan R) (o j e : ℕ) :=
  2 + P.layerWords + ((o*2^32+j)*2+e)

theorem layerAddr_lt (P : Plan R) {i o j e : ℕ}
    (hi : i < 3*P.depth) (ho : o < P.width) (hj : j < 6) (he : e < 2) :
    P.layerAddr i o j e < P.length := by
  have h₁ := Nat.mul_le_mul_right P.width (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h₁
  have h₂ := Nat.mul_le_mul_right 6 (show i*P.width+o < 3*P.depth*P.width by omega)
  rw [Nat.succ_mul] at h₂
  unfold layerAddr length layerWords
  omega

theorem pairAddr_lt (P : Plan R) {o j e : ℕ}
    (ho : o < P.width) (hj : j < 2^32) (he : e < 2) : P.pairAddr o j e < P.length := by
  have h := Nat.mul_le_mul_right (2^32) (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at h
  unfold pairAddr length
  omega

theorem datum_layer (P : Plan (ZMod b)) {i o j e : ℕ}
    (hi : i < 3*P.depth) (ho : o < P.width) (hj : j < 6) (he : e < 2) :
    P.datum (P.layerAddr i o j e) =
      if e=0 then (P.layer i o j).coeff.val else (P.layer i o j).src := by
  have h₁ := Nat.mul_le_mul_right P.width (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h₁
  have h₂ := Nat.mul_le_mul_right 6 (show i*P.width+o < 3*P.depth*P.width by omega)
  rw [Nat.succ_mul] at h₂
  have h₃ : ((i*P.width+o)*6+j)*2+e < P.layerWords := by
    unfold layerWords
    omega
  have h4 := divmod_row (a:=(i*P.width+o)*6+j) he
  have h5 := divmod_row (a:=i*P.width+o) hj
  have h6 := divmod_row (a:=i) ho
  have h0 : P.layerAddr i o j e ≠ 0 := by unfold layerAddr; omega
  have h1 : P.layerAddr i o j e ≠ 1 := by unfold layerAddr; omega
  have hd : P.layerAddr i o j e - 2 = ((i*P.width+o)*6+j)*2+e := by
    unfold layerAddr
    omega
  simp only [datum, h0, h1, hd, h₃, ↓reduceIte, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

theorem datum_pair (P : Plan (ZMod b)) {o j e : ℕ}
    (hj : j < 2^32) (he : e < 2) :
    P.datum (P.pairAddr o j e) =
      if e=0 then (P.pairs o j).1 else (P.pairs o j).2 := by
  have h4 := divmod_row (a:=o*2^32+j) he
  have h5 := divmod_row (a:=o) hj
  have h0 : P.pairAddr o j e ≠ 0 := by unfold pairAddr; omega
  have h1 : P.pairAddr o j e ≠ 1 := by unfold pairAddr; omega
  have hd : P.pairAddr o j e - 2 = P.layerWords + ((o*2^32+j)*2+e) := by
    unfold pairAddr
    omega
  have hl : ¬ P.layerWords + ((o*2^32+j)*2+e) < P.layerWords := by omega
  have hs : P.layerWords + ((o*2^32+j)*2+e) - P.layerWords = ((o*2^32+j)*2+e) := by omega
  simp only [datum, h0, h1, hd, hl, hs, ↓reduceIte, h4.1, h4.2, h5.1, h5.2]

end Plan
end BSV2.Appendix.Product.Tape