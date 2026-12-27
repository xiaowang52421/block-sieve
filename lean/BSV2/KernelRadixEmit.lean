import BSV2.KernelRadixBuild
import BSV2.LunaSpaceFourierListing
import BSV2.LunaMovesFourierTemplate
import BSV2.Uniform

/-! The same fixed program emits all gates, coefficients and output references in order. The choice of exponent and program precedes the width. -/
namespace BSV2.Appendix.Gen.Emit.Radix
open RAM
variable {K : Type} [CommRing K] [Fintype K] [DecidableEq K] {l j q : ℕ} [NeZero l]
  {r : K ≃ Fin q} {F : Phase K l} {T : Template K l}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {k i : X → ℕ}

private theorem join_cost {l : ℕ} [NeZero l] (k d e : ℕ) :
    l^k*(k+2)^d+(k+2)^e ≤ l^k*(k+2)^(max d e+1) := by
  have a := Nat.pow_le_pow_right (by omega : 0<k+2) (le_max_left d e)
  have b := Nat.pow_le_pow_right (by omega : 0<k+2) (le_max_right d e)
  have hp : 0 < l^k := pow_pos (NeZero.pos l) _
  have h := Nat.add_le_add (Nat.mul_le_mul_left (l^k) a)
    (b.trans (Nat.le_mul_of_pos_left _ hp))
  rw [← Nat.mul_two] at h
  rw [pow_succ,← mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

theorem emit (r : K ≃ Fin q) (hl : l=2 ∨ l=3) (hj : 1 ≤ j) (h : Valid F j T) :
    ∃ (c : Cmd) (d : ℕ), ∀ k : ℕ, ∃ w,
      Cmd.Runs 0 (RAM.push 0 k) (2^((k+1)*(3*d))) (l^k*(k+2)^d) w c ∧
      Listing r (tensorOrder l k) (tensorTable F T h.1 h.2.1 k) w := by
  obtain ⟨c,d,hc⟩ := pages r (by omega : 2 ≤ l) hj h
  obtain ⟨e,he⟩ := publish_ok l (coefficient l T) (NeZero.pos l)
  refine ⟨.seq c (publish l (coefficient l T)),max d e+1,fun k => ?_⟩
  obtain ⟨w,hw,hs⟩ := hc k
  obtain ⟨z,hz,hL⟩ := he r (tensorOrder l k) _ hs
  have hp : 0 < (k+2)*l^k := Nat.mul_pos (by omega) (pow_pos (NeZero.pos l) _)
  have hh := word_limit hl k (max d e+1)
  have h₁ := (Nat.pow_le_pow_right hp (show d ≤ max d e+1 by omega)).trans hh
  have h₂ := (Nat.pow_le_pow_right hp (show e ≤ max d e+1 by omega)).trans hh
  exact ⟨z,(Cmd.seq_ok (raisePeak hw h₁) (raisePeak hz h₂)).mono (join_cost ..),hL⟩

def Uniform (r : K ≃ Fin q) (l : ℕ) [NeZero l] (ζ : K) (α : ℝ) : Prop :=
  ∃ (C d : ℕ) (c : Cmd), ∀ k : ℕ, ∃ (P : DAG K (Fin k → Fin l) (Fin k → Fin l)) (w : Mem),
    P.Good (tensor l ζ k) ∧ (P.count:ℝ) ≤ (C:ℝ)*(l:ℝ)^k*((k:ℝ)+1)^α ∧
    Cmd.Runs 0 (RAM.push 0 k) (2^((k+1)*(3*d))) (l^k*(k+2)^d) w c ∧
    Listing r (tensorOrder l k) P w

omit [DecidableEq K] in
theorem uniform_of_local {p ν : ℕ} [Fact p.Prime] [Fact l.Prime] {α : ℝ}
    (r : K ≃ Fin q) (F : Phase K l) (D : LocalData K p ν) (hl : l=2 ∨ l=3)
    (hp : p.Coprime l) (ha : 1/2 < α) : Uniform r l F.root α := by
  classical
  obtain ⟨j,hj,hj'⟩ := Cost.choose_stage (sub_pos.mpr ha)
  have hja : theta j ≤ α := by unfold theta; linarith
  have hj₁ : 1 ≤ j := by omega
  obtain ⟨T,h⟩ := valid_template_exists F D hl hp j
  obtain ⟨c,d,hc⟩ := emit r hl hj₁ h
  refine ⟨coefficient l T,d,c,fun k => ?_⟩
  obtain ⟨w,hw,hP⟩ := hc k
  obtain ⟨hg,hb⟩ := generated (by omega : 2 ≤ l) hj₁ h hja k
  exact ⟨_,w,hg,hb,hw,hP⟩

end BSV2.Appendix.Gen.Emit.Radix
