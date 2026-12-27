import BSV2.Device

/-! Finite costs for the compressed coefficient table and the two grid
schedules. The parameter c denotes a polynomial allowance for constructing
short objects, never a per-word surcharge during long replay. -/
namespace BSV2.Cost
open Finset Wave Short Supply
variable {p d n L S t c k K a b : ℕ} {α : ℝ} {D : Design p d n L S}
variable {T : Labels n S}

theorem perAddress_ge (D : Design p d n L S) :
    H n ≤ perAddress D ∧ D.layout.e ≤ perAddress D := by
  have h := Nat.le_mul_of_pos_right (H n * D.layout.e) (Nat.succ_pos L)
  exact ⟨(Nat.le_mul_of_pos_right _ D.layout.rankPos).trans h,
    (Nat.le_mul_of_pos_left _ (H_pos n)).trans h⟩

theorem shortSize_ge (D : Design p d n L S) : perAddress D ≤ shortSize D :=
  Nat.le_mul_of_pos_right _ D.layout.lanesPos

def keyBuild (D : Design p d n L S) :=
  Fintype.card Layout.WeightKey * (3*D.layout.len n)

/-- At each extended coefficient: compute the phase and one geometric
sum per coordinate. Also charge reading the key and packing the residue. -/
def constantBuild (D : Design p d n L S) :=
  D.layout.N*(Fintype.card Layout.WeightKey * D.layout.e * D.layout.e * (12*H n+8))

theorem keyBuild_le (D : Design p d n L S) (hh : 16000 ≤ H n) :
    keyBuild D ≤ shortSize D ^ 3 := by
  let u := shortSize D
  have hu : H n ≤ u := (perAddress_ge D).1.trans (shortSize_ge D)
  have hw : H n * D.layout.r ≤ u := Nat.mul_le_mul_right _ (perAddress_ge D).1
  have hr : 3*D.layout.len n ≤ 12*u := by
    rw [Layout.len]
    have h := Nat.mul_le_mul_left D.layout.r (show H n+3 ≤ 4*H n by omega)
    nlinarith only [h,hw]
  have h1 : 12005*12 ≤ u^2 := (by decide : 12005*12 ≤ 16000^2).trans
    (Nat.pow_le_pow_left (hh.trans hu) _)
  rw [keyBuild,key_count]
  calc
    _ ≤ 12005 * (12*u) := Nat.mul_le_mul_left 12005 hr
    _ = 12005*12*u := by ring
    _ ≤ u^2*u := Nat.mul_le_mul_right _ h1
    _ = _ := (pow_succ _ 2).symm

theorem constantBuild_le (D : Design p d n L S) (hh : 16000 ≤ H n) :
    constantBuild D ≤ D.layout.N * perAddress D ^ 5 := by
  let U := perAddress D
  obtain ⟨hH,he⟩ := perAddress_ge D
  have hk : Fintype.card Layout.WeightKey ≤ U := by
    rw [key_count]
    exact (by decide : 5*7^4 ≤ 16000).trans (hh.trans hH)
  have hx : 12*H n+8 ≤ U^2 := by
    have : 16000 ≤ U := hh.trans hH
    have : H n ≤ U := hH
    nlinarith
  unfold constantBuild
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hk he) he) hx).trans
  change U*U*U*U^2 ≤ U^5
  exact le_of_eq (by ring)

def prepPower (t c : ℕ) := setupPower t c + 2

theorem prepPower_ge (t c : ℕ) : 260+c ≤ setupPower t c := by
  unfold setupPower costExponent SparseCount.generationExponent
  omega

set_option exponentiation.threshold 512 in
theorem local_setup_le (D : Design p d n L S) (hl : Smooth n L) (hh : ell n ≤ H n)
    (hc : bigConstant ≤ ell n) (hH : 16000 ≤ H n) :
    localCost (base p) (radix_choice p) (D.layout.len n) D.layout.e ≤ shortSize D ^ 259 := by
  let U := shortSize D
  have hu : H n ≤ U := (perAddress_ge D).1.trans (shortSize_ge D)
  have h : 16000 ≤ U := hH.trans hu
  have hf : 5*localConstant+4 ≤ 64*U := by
    have hh' : bigConstant ≤ U := hc.trans (hh.trans hu)
    unfold bigConstant at hh'
    unfold localConstant
    omega
  apply (localjob_le D hl _).trans
  calc
    _ ≤ 64*U*(64*U)*U^256 := Nat.mul_le_mul
      (Nat.mul_le_mul hf (shortLength_le D)) (Nat.pow_le_pow_left (hh.trans hu) _)
    _ = 4096*U^258 := by ring
    _ ≤ U*U^258 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' _ 258).symm

namespace Device
variable (M : Device D T)

/-- Static work includes the small objects and one copy of the local tape. -/
noncomputable def smallBuild (c : ℕ) :=
  (shortSize D)^c + keyBuild D + M.localNet.gates

noncomputable def longBuild (t c : ℕ) (α : ℝ) :=
  M.gridBuild t c α + constantBuild D * (perAddress D)^c

set_option exponentiation.threshold 512 in
theorem small_le (h : M.Bounds t c k α) (hl : Smooth n L) (hh : ell n ≤ H n)
    (hc : bigConstant ≤ ell n) (hH : 16000 ≤ H n) :
    M.smallBuild c ≤ shortSize D ^ prepPower t c := by
  let U := shortSize D
  have hu : 16000 ≤ U := hH.trans ((perAddress_ge D).1.trans (shortSize_ge D))
  have hu' : 0 < U := by omega
  have he := prepPower_ge t c
  have h₁ := Nat.pow_le_pow_right hu' (show c ≤ setupPower t c by omega)
  have h₂ := (keyBuild_le D hH).trans (Nat.pow_le_pow_right hu' (show 3 ≤ setupPower t c by omega))
  have h₃ := (h.gates.trans (local_setup_le D hl hh hc hH)).trans
    (Nat.pow_le_pow_right hu' (show 259 ≤ setupPower t c by omega))
  have h₄ : 3 ≤ U^2 := (by decide : 3 ≤ 16000^2).trans (Nat.pow_le_pow_left hu _)
  rw [smallBuild,prepPower,pow_add (shortSize D) (setupPower t c)]
  apply le_trans _ (Nat.mul_le_mul_left _ h₄)
  exact (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans_eq (by ring)

theorem long_le (h : M.Bounds t c k α) (hH : 16000 ≤ H n) :
    M.longBuild t c α ≤ D.layout.N * perAddress D ^ prepPower t c := by
  let U := perAddress D
  have hu : H n ≤ U := (perAddress_ge D).1
  have hu' : 0 < U := by omega
  have he := prepPower_ge t c
  have ht : constantBuild D * U^c ≤ D.layout.N * U^setupPower t c := by
    apply (Nat.mul_le_mul_right _ (constantBuild_le D hH)).trans
    rw [Nat.mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu' (by omega))
  have hs : 2*(H n+3)+1 ≤ U^2 := by nlinarith
  rw [longBuild,prepPower,pow_add,← Nat.mul_assoc]
  exact (Nat.add_le_add (M.grid_le h) ht).trans
    ((by ring : (H n+3)*(2*(D.layout.N*U^setupPower t c)) + D.layout.N * U^setupPower t c =
      D.layout.N*U^setupPower t c*(2*(H n+3)+1)).le.trans (Nat.mul_le_mul_left _ hs))

end Device
end BSV2.Cost
