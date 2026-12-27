import BSV2.BundleOperand

/-! The two operands, the full product, the transform workspace and
the split stack share a fixed polynomial address interval. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle
open BSV2.Bundle renaming limit → packetLimit
variable {n b v D B a r w : ℕ}

def arena (n : ℕ) := 8*n+Short.space 30 n (2*n)
def stackBase (n w : ℕ) := w+arena n
def scratchSize (n : ℕ) := arena n+room n
def second (n v w : ℕ) := w+rows n v
def result (n v w : ℕ) := w+2*rows n v
def workBase (n v w : ℕ) := w+4*rows n v
def job (n v w : ℕ) : Short.Job :=
  ⟨order n,h n,rounds (rootCount n v),rows n v,w,second n v w,result n v w,workBase n v w⟩

structure Zone (n b v D a r w B : ℕ) : Prop where
  fit : Fit n b v D (stackBase n w) B
  page : D+1+4*n+4 ≤ a
  trim : r+packetLimit n ≤ a
  cells : a+Prefix.capacity n ≤ w

namespace Zone
variable (z : Zone n b v D a r w B)
include z

theorem addresses :
    w+rows n v ≤ second n v w ∧ second n v w+rows n v ≤ result n v w ∧
    result n v w+2*rows n v ≤ workBase n v w ∧ workBase n v w ≤ stackBase n w ∧
    stackBase n w+room n ≤ B := by
  have h := z.fit.reg.rows_bound.2.2
  have hh := z.fit.right
  unfold second result workBase stackBase arena
  unfold stackBase arena at hh
  omega

theorem job_ok : Short.Valid (job n v w) 30 (stackBase n w) B := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := z.addresses
  have he := z.fit.large.arithmetic z.fit.word
  refine ⟨he,rfl,rfl,depth_le ((front_cut n z.fit.reg.pos).root_bound z.fit.reg.toOrdinary),
    ?_,h₂,h₃,?_,(Nat.le_add_right ..).trans h₅⟩
  · change w+rows n v ≤ result n v w
    unfold result; omega
  · have hb := z.fit.reg.rows_bound.2.2
    have hl : h n ≤ n := (Nat.le_succ _).trans
      (by have := z.fit.cap_bound.2.1; have := z.fit.large.size
          have := Boundary.cap_domain (H:=H n) (ell:=ell n) rfl (by omega)
          exact ((Nat.le_self_pow (by decide : 6≠0) (ell n)).trans this).trans z.fit.cap_bound.2.1)
    have ht : Short.space 30 (h n) (rows n v) ≤ Short.space 30 n (2*n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hl 2)) hb
    change workBase n v w+Short.space 30 (h n) (rows n v) ≤ stackBase n w
    unfold workBase stackBase arena
    omega

theorem scratch : w+scratchSize n ≤ B := by
  have := z.fit.right
  rwa [scratchSize,← Nat.add_assoc]

end Zone

theorem scratch_le (n : ℕ) : scratchSize n ≤ 1000*(n+2)^2 := by
  unfold scratchSize arena Short.space room
  nlinarith [Nat.zero_le n]

end BSV2.RAM.Packets
