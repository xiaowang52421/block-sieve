import BSV2.Vandermonde

/-! Charge a real remainder tree to the row-encoding budget in §3. -/
namespace BSV2.Coding
open SparseCount ShortCost Finset
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {s k c p ν l h u q H d : ℕ}

def treeNode (l : ℕ) (hl : l=2 ∨ l=3) (u x : ℕ) :=
  4*u^2*nodeFee l hl (x-1)

def byLevel (f : ℕ → ℕ → ℕ) (u h : ℕ) :=
  ∑ i ∈ range (h+1), 2^(h-i)*f u (2^i+1)

theorem level_succ (f : ℕ → ℕ → ℕ) (u h : ℕ) :
    byLevel f u (h+1) = 2*byLevel f u h + f u (2^(h+1)+1) := by
  unfold byLevel
  rw [sum_range_succ,Nat.sub_self,pow_zero,one_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show h+1-i=h-i+1 by omega,pow_succ']
  ring

theorem encode_layer (hl : l=2 ∨ l=3) (u h : ℕ) :
    2*u^2*treeFee l hl h ≤ byLevel (treeNode l hl) u h := by
  induction h with
  | zero => simp [treeFee]
  | succ h ih =>
    rw [level_succ, treeFee,treeNode,Nat.add_sub_cancel]
    nlinarith only [ih]

theorem tree_le (hl : l=2 ∨ l=3) (u s : ℕ) :
    2*u^2*treeFee l hl (Nat.clog 2 s) ≤ treeWork (treeNode l hl) u s := by
  refine (encode_layer _ _ _).trans ?_
  simp [treeWork,levelWork,byLevel]

theorem node_bound (hl : l=2 ∨ l=3) {x : ℕ} (hu : u ≤ 2*d)
    (he : 16 ≤ d) (hH : H < 2^d) (hC : 16000 ≤ d) (hx : 1 ≤ x) (hx' : x ≤ 4*H+1) :
    treeNode l hl u x ≤ d^90*x := by
  have hbits := nodeBits he hH (show 1 ≤ 1 by decide) (by omega) hx hx'
  rw [one_mul] at hbits
  have hb : bits (x-1) ≤ d^2 :=
    (bits_mono (Nat.sub_le x 1)).trans (by omega)
  have hu' : 4*u^2 ≤ d^4 := by
    have hh : u^2 ≤ (2*d)^2 := Nat.pow_le_pow_left hu _
    have h : 16 ≤ d^2 := by nlinarith
    have := Nat.mul_le_mul_right (d^2) h
    nlinarith
  have hwork : nodeFee l hl (x-1) ≤ 2^34*16000*x*(d^2)^32 := by
    have hw := work_linear hl 16000 (x-1)
    have h₁ : nodeFee l hl (x-1) ≤ 2*(work l 16000 hl (x-1) + 16000*(x-1)) := by
      unfold nodeFee;omega
    apply (h₁.trans (Nat.mul_le_mul_left 2 hw)).trans
    have hy := Nat.mul_le_mul (Nat.mul_le_mul_left (2^33*16000) (Nat.sub_le x 1))
      (Nat.pow_le_pow_left hb 32)
    exact (Nat.mul_le_mul_left 2 hy).trans_eq (by ring)
  have hpow : 2^34 ≤ d^9 :=
    (by decide : 2^34 ≤ 16^9).trans (Nat.pow_le_pow_left he _)
  calc
    _ ≤ d^4 * (2^34*16000*x*(d^2)^32) := Nat.mul_le_mul hu' hwork
    _ ≤ d^4 * (d^9*d*x*(d^2)^32) := by gcongr
    _ = d^78*x := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))

theorem eval_law (hl : l=2 ∨ l=3) (he : 16000 ≤ d) (hH : H < 2^d)
    (hq : 90 ≤ q) : NodeLaw H d q (treeNode l hl) := by
  intro u hu x hx hx'
  exact (node_bound hl hu (by omega) hH he hx hx').trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hq))

section Encoding
variable (B : PowerVec R E c)
def scalar (x : Fin k → R) (i : Fin k × Fin c) : R :=
  if i.2.val=0 then x i.1 else 0

theorem scalar_cost (k c : ℕ) : Feasible (R:=R) (O:=Fin k × Fin c) scalar 0 := by
  let s (i : Fin k × Fin c) := if i.2.val=0 then some i.1 else none
  apply (Feasible.copy s).congr
  intro x i
  simp only [scalar,wires,s]
  split <;> rfl

theorem decode_scalar (hc : 0 < c) (x : Fin k → R) (i : Fin k) :
    B.unpack (scalar x) i = algebraMap R E (x i) := by
  unfold PowerVec.unpack PowerVec.decode
  rw [sum_eq_single_of_mem (⟨0,hc⟩: Fin c) (mem_univ _)]
  · simp [scalar]
  · intro a _ ha
    have hh : a.val ≠ 0 := fun h => ha (Fin.ext h)
    simp [scalar,hh]

def sampleCode (z : Fin s → E) (x : Fin k → R) :=
  B.pack (eval z (algebraMap R E ∘ x))

theorem sample_feasible [Nontrivial E] (hc : 0 < c) (hl : l=2 ∨ l=3)
    (hu : IsUnit (l:E)) (z : Fin s → E) (hk : 0 < k) (hs : k ≤ s) :
    Feasible (sampleCode B z (k:=k)) (2*c^2*treeFee l hl (Nat.clog 2 s)) := by
  have h := B.expand_net (eval_cost hl hu z hk hs)
  have he := (scalar_cost (R:=R) k c).seq h
  rw [zero_add] at he
  apply he.congr
  intro x i
  have heq : B.unpack (scalar x) = algebraMap R E ∘ x := funext fun j => decode_scalar B hc x j
  rw [PowerVec.lift,heq]
  rfl

end Encoding

def evalBudget (p : ℕ) := treeNode (Supply.base p) (Cost.radix_choice p)

theorem code_bound (A : CodeField p ν s) (hp : p.Prime) (hk : 0 < k) (hs : k ≤ s) :
    Feasible (sampleCode A.basis A.z (k:=k)) (treeWork (evalBudget p) (extDegree p s) s) := by
  let _ := A.ntrivial hp
  apply (sample_feasible A.basis A.pos (Cost.radix_choice p) (A.unit_radix hp) A.z hk hs).mono
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left A.small 2))) (tree_le (Cost.radix_choice p) _ _)

end BSV2.Coding

