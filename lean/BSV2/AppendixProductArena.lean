import BSV2.AppendixProductSpace

/-! One arena is divided into three areas of size 2*volume and
a temporary transform area of size 3*volume. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost

def area (h Q U j : ℕ) := h+j*volume Q U
def left (h Q U : ℕ) := area h Q U 2
def right (h Q U : ℕ) := area h Q U 4
def temp (h Q U : ℕ) := area h Q U 6

structure Arena (b L B Q U l h : ℕ) : Prop where
  space : Space b L B
  modulus : ModFits b B
  rows : 0<Q
  order : 0<U
  small : l=2 ∨ l=3
  threshold : 2^32≤B
  arithmetic : 144*U+144≤B
  peak : h+storage Q U≤B

structure Slice (Q U q u : ℕ) : Prop where
  rows : 0<q
  order : 0<u
  size : u≤U
  capacity : volume q u ≤ volume Q U

namespace Arena
variable (env : Arena b L B Q U l h)
include env

theorem start : Slice Q U Q U := ⟨env.rows,env.order,le_rfl,le_rfl⟩

theorem layer (i : ℕ) : Slice Q U (Product.rows l Q U i) (Product.size l U i) :=
  ⟨Product.rows_pos env.small env.rows i,(size_bound env.small env.order i).1,
    (size_bound env.small env.order i).2,volume_decreases env.small Q U i⟩

theorem bounds :
    h≤left h Q U ∧ left h Q U≤right h Q U ∧ right h Q U≤temp h Q U ∧
    temp h Q U+3*volume Q U=h+storage Q U ∧ h+storage Q U≤B := by
  unfold left right temp area storage
  have := env.peak
  unfold storage at this
  omega

theorem capacity (hs : Slice Q U q u) :
    q≤B ∧ u≤B ∧ q*u≤volume Q U ∧ h+q*(2*u)≤B ∧
    left h Q U+q*u≤right h Q U ∧ right h Q U+q*u≤temp h Q U := by
  have h₁ := env.peak
  have h₂ := env.arithmetic
  have h₃ := hs.size
  have h₄ := Nat.le_mul_of_pos_right q hs.order
  obtain ⟨h₅,h₆⟩ := pair_room hs.capacity
  unfold left right temp area
  unfold storage at h₁
  omega

theorem school (hs : Slice Q U q u) :
    School b L B q u (left h Q U) (right h Q U) h := by
  have ht := env.peak
  unfold storage at ht
  obtain ⟨h₁,h₂⟩ := pair_room hs.capacity
  refine ⟨env.space,hs.rows,hs.order,?_,?_,?_,Or.inr ?_,Or.inr ?_⟩ <;>
    (try simp only [left,right,area]) <;> omega

theorem work (hs : Slice Q U q u) (hb : 32<bits u)
    (ha : a≤right h Q U) :
    Task b L B q u (radix l u) (degree l u) l (halfWidth l u) (radixExp l u)
      a (temp h Q U) := by
  have hl := env.small
  have ht := env.peak
  have hu := env.arithmetic
  have hv := hs.size
  have h₀ := degree_pos hl hs.order
  have h₁ := degree_step hl hs.order
  have h₂ := radix_lt hl hb
  have h₃ := degree_twice hl hs.order
  have h₄ := radix_div hl hs.order
  have h₅ : 0 < radix l u/l := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at h₄
    exact (radix_pos hl u).ne h₄
  have h₆ := (pair_room hs.capacity).2
  obtain ⟨h₇,h₈⟩ := sheets_room hl hb hs.capacity
  unfold right area at ha
  unfold storage at ht
  refine ⟨⟨env.space,hs.rows,h₀,by omega,hl,rfl,by omega,?_⟩,hs.order,half_pos hl hs.order,
    ?_,?_,?_⟩
  · unfold sheet temp area;omega
  · unfold halfWidth;omega
  · unfold temp area;omega
  · unfold temp area;omega

end Arena

end BSV2.Appendix.Product.Machine
