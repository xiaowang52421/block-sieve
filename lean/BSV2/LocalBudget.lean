import BSV2.Fusion

/-! The frequency-product count follows from the constructed circuits, with shared
wiring across frequencies. The precomputation of constant rows is a separate cost. -/
namespace BSV2.Cost
open Supply Short ShortCost Filter
variable {p b d n S L s c l : ℕ}

def localConstant := (polyFactor 16000 * 10 + 6)

theorem subjob_le (D : Design p d n L S) (hl : Smooth n L) (hlam : l=2 ∨ l=3)
    (hs : 0 < s) (hw : 2*c*s ≤ shortLength D) :
    extCost l hlam s c ≤ localConstant * (c*s) * ell n^256 := by
  have h₁ := short_quasilinear hl hw hlam 16000
  have h₂ := short_quasilinear hl ((Nat.le_mul_of_pos_right _ hs).trans hw) hlam 16000
  have hp := Nat.pow_pos (n:=256) (ell_pos n)
  have hh : c*s ≤ c*s*ell n^256 := Nat.le_mul_of_pos_right _ hp
  unfold extCost localConstant
  nlinarith only [h₁,Nat.mul_le_mul_left s h₂,hh]

theorem localjob_le (D : Design p d n L S) (hl : Smooth n L) (hlam : l=2 ∨ l=3) :
    localCost l hlam (D.layout.len n) D.layout.e ≤
      (5*localConstant+4)*shortLength D*ell n^256 := by
  let s := D.layout.len n
  have hp : 0 < s := Nat.mul_pos D.layout.lanesPos (by omega)
  have hx : 2*D.layout.e*(2*s) ≤ shortLength D := by
    have h : 4*(H n+3) ≤ 64*H n := by have := H_pos n;omega
    have he := Nat.mul_le_mul_left (D.layout.e*D.layout.r) h
    unfold s Layout.len shortLength
    convert he using 1 <;> ring
  have hy : 2*D.layout.e*s ≤ shortLength D :=
    (Nat.mul_le_mul_left _ (by omega : s ≤ 2*s)).trans hx
  have h1 := subjob_le D hl hlam hp hy
  have h2 := subjob_le D hl hlam (by omega) hx
  have he : D.layout.e*s ≤ shortLength D := by nlinarith only [hy,Nat.zero_le (D.layout.e*s)]
  have he1 := Nat.mul_le_mul_right (ell n^256) he
  have he2 := Nat.mul_le_mul_left localConstant he1
  have hu := Nat.le_mul_of_pos_right (D.layout.e*s) (Nat.pow_pos (n:=256) (ell_pos n))
  change localCost l hlam s D.layout.e ≤ _
  unfold localCost
  nlinarith only [h1,h2,he1,he2,hu]

def localCoeff (b : ℕ) := freqFactor b (5*localConstant+4)

theorem radix_unit (d : ℕ) (hp : p.Prime) :
    IsUnit (base p : ZMod (p^(d+1))) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((base_coprime hp).symm.pow_right _)

theorem radix_choice (p : ℕ) : base p=2 ∨ base p=3 := by unfold base; split <;> simp

theorem local_circuits (D : Design p d n L S) (hp : p.Prime) (hl : Smooth n L)
    (hb : 2 ≤ b) (hN : H n ≤ D.layout.N) :
    ∃ K : LocalKernel (PowerVec.ofData D.data) (D.layout.len n),
      K.gates ≤ localCost (base p) (radix_choice p) (D.layout.len n) D.layout.e ∧
      repetitions D b * K.gates ≤ localCoeff b * ell n^256 * S := by
  have hpp : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt⟩
  obtain ⟨K,hK⟩ := Short.local_kernel (PowerVec.ofData D.data)
    D.layout.rankPos (radix_choice p) (radix_unit d hp) (D.layout.len n)
  exact ⟨K,hK,all_frequencies hb hN (hK.trans (localjob_le D hl (radix_choice p)))⟩

theorem local_fits (D : Design p d n L S) (hp : p.Prime) (hl : Smooth n L)
    (hb : 2 ≤ b) (hN : H n ≤ D.layout.N) {k : ℕ} (hk : 256 ≤ k) (hc : localCoeff b ≤ k+1) :
    ∃ K : LocalKernel (PowerVec.ofData D.data) (D.layout.len n),
      repetitions D b * K.gates ≤ load n k * S := by
  obtain ⟨K,_,hK⟩ := local_circuits D hp hl hb hN
  exact ⟨K,hK.trans (Nat.mul_le_mul_right _ (absorb_load _ hc hk))⟩

end BSV2.Cost

