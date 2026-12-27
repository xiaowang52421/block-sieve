import BSV2.BundleDepth

/-! Stack records for one root. In either direction a single shift
is enough. The shift and both other fields fit in individual words. -/
namespace BSV2.Bundle
open Finset Boundary
variable {n v i c j x b : ℕ}

structure Node where
  level : ℕ
  tail : ℕ
  shift : ℕ

namespace Node
variable {u : Node}

def Cross (n v : ℕ) (u : Node) := u.tail ≤ n.sqrt ∧ n.sqrt < u.tail*part v u.level
def weight (n v : ℕ) (u : Node) := visits n v u.level u.tail
def arity (v : ℕ) (u : Node) := exponent v u.level+1

def kid (rev : Bool) (n v : ℕ) (u : Node) (j : ℕ) : Node :=
  ⟨u.level-1,u.tail*prime v u.level^j,
    u.shift + delta n (part v (u.level-1)) (if rev then exponent v u.level-j else j)⟩

structure Sound (n v : ℕ) (u : Node) : Prop where
  pos : 0 < v
  depth : u.level ≤ degree v
  divides : u.tail ∈ (rest v u.level).divisors
  fits : tau (part v u.level) ≤ cap n
  space : u.shift+2*span n (part v u.level) ≤ 3*slots n

theorem Sound.root (hv : 0<v) (hi : i ≤ degree v) (hc : c ∈ (rest v i).divisors)
    (hp : tau (part v i) ≤ cap n) (hx : x ≤ slots n) :
    Sound n v ⟨i,c,x⟩ := ⟨hv,hi,hc,hp,by dsimp only; have := span_le hp; omega⟩

theorem cross_pos (h : Cross n v u) : 0 < u.level := by
  by_contra! h0
  obtain ⟨ha,hb⟩ := h
  rw [Nat.eq_zero_of_le_zero h0,part_zero,Nat.mul_one] at hb
  omega

theorem Sound.bound (h : Sound n v u) : 0 < u.tail ∧
    u.tail ≤ u.tail*part v u.level ∧ u.tail*part v u.level ≤ v := by
  refine ⟨Nat.pos_of_mem_divisors h.divides,Nat.le_mul_of_pos_right _ (prefix_pos ..),?_⟩
  rw [Nat.mul_comm]
  have hl := Nat.le_of_dvd (row_cut h.pos u.level).right (Nat.dvd_of_mem_divisors h.divides)
  exact (Nat.mul_le_mul_left _ hl).trans_eq (row_cut h.pos u.level).mul

theorem Sound.bounds (h : Sound n v u) (l : Large n b) (hv : v ≤ n) :
    u.level ≤ n ∧ u.tail ≤ n ∧ u.shift ≤ 3*n := by
  have hh := (h.depth.trans (RAM.Factors.card_le h.pos)).trans hv
  have hl := l.slots_le.trans ((RAM.height_le (Nat.sqrt_pos.mp l.sqrt_pos)).trans (Nat.sqrt_le_self _))
  have hb := h.bound
  have hs := h.space
  omega

theorem Sound.child (h : Sound n v u) (rev : Bool) (hi : 0 < u.level) (hj : j < arity v u) :
    Sound n v (kid rev n v u j) := by
  obtain ⟨i,c,x⟩ := u
  cases i with
  | zero => exact False.elim (by exact Nat.not_lt_zero _ hi)
  | succ i =>
    have hh : i < degree v := h.depth
    have hc : c ∈ (rest v (i+1)).divisors := h.divides
    have hj' : j ≤ exponent v (i+1) := Nat.le_of_lt_succ hj
    have hp : tau (part v (i+1)) ≤ cap n := h.fits
    have hx : x+2*span n (part v (i+1)) ≤ 3*slots n := h.space
    rw [tau_step hh] at hp
    refine ⟨h.pos,hh.le,?_,(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hp,?_⟩
    · change c*prime v (i+1)^j ∈ (rest v i).divisors
      refine Nat.mem_divisors.mpr ⟨?_,(row_cut h.pos i).right.ne'⟩
      rw [rest_step h.pos hh]
      exact Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hc) (Nat.pow_dvd_pow _ hj')
    · simp only [kid,Nat.add_sub_cancel]
      have he : span n (part v (i+1)) = span n (part v i)*(exponent v (i+1)+1) := by
        rw [span,tau_step hh,span,Nat.mul_assoc]
      rw [he] at hx
      have hl : (if rev then exponent v (i+1)-j else j) ≤ exponent v (i+1) := by split <;> omega
      have hs := span_pos n (row_cut h.pos i).left
      have ht := Nat.mul_le_mul hl (show span n (part v i)+1 ≤ 2*span n (part v i) by omega)
      unfold delta
      nlinarith only [hx,ht]

theorem weight_step (rev : Bool) (h : Cross n v u) :
    weight n v u = 1+∑ j ∈ range (arity v u), weight n v (kid rev n v u j) := by
  have hp := cross_pos h
  obtain ⟨_|i,c,x⟩ := u
  · exact False.elim (Nat.not_lt_zero _ hp)
  exact visits_step (v:=v) (i:=i) (c:=c) h

theorem weight_stop (h : ¬Cross n v u) : weight n v u = 1 := visits_stop h

end Node
end BSV2.Bundle
