import BSV2.RadixRows

/-! Numeric size and digit bounds for every row of the product. -/
namespace BSV2.Radix
open Finset
variable {ι : Type*} {R W K q A : ℕ} {s : Finset ι} {x y e : ι → ℕ}

structure Light (R A : ℕ) (s : Finset ι) (x y : ι → ℕ) : Prop where
  room : 2*A ≤ R
  first : ∑ i ∈ s, x i < A
  second : ∑ i ∈ s, y i < A
  both : (∑ i ∈ s, x i)*(∑ i ∈ s, y i) < A

theorem Light.base (h : Light R A s x y) : 1<R := by
  have := h.room
  have := h.first
  omega

theorem chunk_lt (hW : 0<W) (hx : ∑ i ∈ s, x i < R) (e : ι → ℕ) (a : ℕ) :
    chunk R W s x e a < R^W := by
  apply sparse_lt hW (by omega)
  · exact (sum_le_sum (fun i _ => by split <;> omega)).trans_lt hx
  · exact fun _ _ => Nat.mod_lt _ hW

theorem deg_lt (e : ι → ℕ) (hW : 0<W) (p : ι × ι) : degree W e p < 2*W := by
  have := Nat.mod_lt (e p.1) hW
  have := Nat.mod_lt (e p.2) hW
  unfold degree
  omega

theorem Light.raw_lt (h : Light R A s x y) (hW : 0<W) (e : ι → ℕ) (q : ℕ) :
    exactRow R W s x y e q < R^(2*W) := by
  have h₁ := (mass_le s x y e q W).trans_lt h.both
  have h₂ := h.room
  exact sparse_lt (by omega) (by omega) (by omega) (fun p _ => deg_lt e hW p)

theorem Light.row_small (h : Light R A s x y) (e : ι → ℕ) (W q : ℕ) :
    Small A R (exactRow R W s x y e q) := by
  have h₁ := (mass_le s x y e q W).trans_lt h.both
  intro i
  rw [exactRow,sparse_digit h.room h₁]
  exact (sum_le_sum (fun t _ => by split <;> omega)).trans_lt h₁

def overlap (R W : ℕ) (f : ℕ → ℕ) (q : ℕ) :=
  f q % R^W + if 0<q then f (q-1)/R^W else 0

theorem Light.lower (h : Light R A s x y) (e : ι → ℕ) (W q : ℕ) :
    Clean R A W (exactRow R W s x y e q % R^W) := by
  have hr := Nat.zero_lt_of_lt h.base
  have ha := h.first
  have hx := Nat.mod_lt (exactRow R W s x y e q) (pow_pos hr W)
  refine ⟨hx,fun i => ?_⟩
  rcases lt_or_ge i W with hi|hi
  · rw [at_mod _ hi]; exact h.row_small e W q i
  · rw [digit_out hx hr hi]; omega

theorem Light.upper (h : Light R A s x y) (hW : 0<W) (e : ι → ℕ) (q : ℕ) :
    Clean R A W (if 0<q then exactRow R W s x y e (q-1)/R^W else 0) := by
  have hr := Nat.zero_lt_of_lt h.base
  split
  · have hl := h.raw_lt hW e (q-1)
    rw [two_mul,pow_add] at hl
    exact ⟨(Nat.div_lt_iff_lt_mul (pow_pos hr _)).mpr hl,(h.row_small e W (q-1)).right W⟩
  · exact Clean.zero hr (Nat.zero_lt_of_lt h.first) W

theorem Light.overlap_lt (h : Light R A s x y) (hW : 0<W) (e : ι → ℕ) (q : ℕ) :
    overlap R W (exactRow R W s x y e) q < R^W :=
  (h.lower e W q).add_lt (h.upper hW e q) h.room

end BSV2.Radix
