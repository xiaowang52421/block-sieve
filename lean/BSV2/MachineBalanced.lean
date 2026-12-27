import BSV2.MachineProfile

/-! The actual selector for any fixed rational exponent in the paper interval. Parameters are numerals for a fraction, with no real arithmetic in the machine. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open Asymptotics Cost Filter
variable {b : ℕ} {α : ℝ}
open AtResolution

theorem rational_exponent (u : ℚ) (hl : (1:ℝ)/2 ≤ (u:ℝ)) (hu : (u:ℝ) ≤ 1) :
    ∃ a d : ℕ, 0 < d ∧ 4*a ≤ d ∧ ((u:ℝ)-1/2)/2 = (a:ℝ)/d := by
  let t : ℚ := (u - 1/2)/2
  have ht : (t:ℝ) = ((u:ℝ)-1/2)/2 := by dsimp [t]; push_cast; rfl
  have hd : 0 < (t.den:ℝ) := by exact_mod_cast t.den_pos
  have hp : 0 ≤ (t.num:ℝ) := by
    have hx : 0 ≤ (t:ℝ) := by rw [ht]; linarith
    rw [Rat.cast_def] at hx
    simpa only [zero_mul] using (le_div_iff₀ hd).mp hx
  have hn : 0 ≤ t.num := by exact_mod_cast hp
  have he : ((u:ℝ)-1/2)/2 = (t.num.toNat:ℝ)/t.den := by
    rw [← ht, Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  refine ⟨t.num.toNat,t.den,t.den_pos,?_,he⟩
  have hb : (t.num.toNat:ℝ)/t.den ≤ 1/4 := by rw [← he]; linarith
  have hh := (div_le_iff₀ hd).mp hb
  have h : (4:ℝ)*t.num.toNat ≤ t.den := by linarith
  exact_mod_cast h

theorem Linked.rational {u : ℚ} (h : Linked b (u:ℝ))
    (hl : (1:ℝ)/2 ≤ (u:ℝ)) (hu : (u:ℝ) ≤ 1) :
    ∃ (q : Cmd) (k a d : ℕ), ResolutionProfile b (u:ℝ) k q ∧ 0 < d ∧
      4*a ≤ d ∧ ((u:ℝ)-1/2)/2 = (a:ℝ)/d ∧ Selected b a d k q := by
  obtain ⟨q,k,hp,hs⟩ := h
  obtain ⟨a,d,hd,ha,he⟩ := rational_exponent u hl hu
  exact ⟨q,k,a,d,hp,hd,ha,he,hs a d hd ha (by linarith)⟩

theorem Linked.curve (h : Linked b α) : Curve b α := by
  obtain ⟨q,k,⟨K,R,C,hp,_,hh⟩,_⟩ := h
  exact ⟨K,R,k,C,_,_,hp,hh⟩

end BSV2.RAM.Machine
