import BSV2.BundleDecode

/-! Time bounds for divisor and degree queries. An ordinary page uses
poly(ell) time. A direct exceptional query uses O(H^2) instructions. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle ArithmeticFunction BlockSieve.Digits Mixed
variable {n v D B i k L U j t r W : ℕ} {m s : Mem} {e g : Expr}

structure Budget (v L U : ℕ) : Prop where
  axes : degree v ≤ L
  powers : ∀ i, i < degree v → exponent v (i+1) ≤ U

theorem Regular.budget (h : Regular n v) : Budget v (30*ell n) (80*ell n) := by
  refine ⟨?_,h.small⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [Nat.mul_comm 30,pow_mul]
  exact (Boundary.tau_ge_binary h.pos).trans (h.count.trans
    (Nat.pow_le_pow_left (Boundary.log_height rfl).le _))

theorem full_budget (hv : v ∈ Boundary.V n n.sqrt W) : Budget v (2*H n) (2*H n) := by
  have hh := Boundary.omega_height rfl rfl hv
  refine ⟨(Boundary.primeCount_le_omega v).trans hh,fun i hi => ?_⟩
  exact (Finset.single_le_sum (f:=fun p => v.factorization p)
    (fun _ _ => Nat.zero_le _) (prime_next hi).1).trans hh

def decodeValue (wt : Bool) := fold (load (reg 1)) (lit (if wt then 0 else 1)) (advance wt)
def decodeTime (L U : ℕ) := 5+L*(50+6*U)
def pickTime (n : ℕ) := decodeTime (30*ell n) (80*ell n)
def directTime (n : ℕ) := decodeTime (2*H n) (2*H n)

theorem decode_ok (h : Page n v D B m) (hb : Budget v L U)
    (wt : Bool) (hs : s 0=k) (hd : s 1=D) (hk : k ≤ B) :
    Runs m s B (decodeTime L U)
      (if wt then cardFactors (value (axes v) k) else value (axes v) k) (decodeValue wt) := by
  have hy := h.small
  have H := h.length hd
  have A := lit_ok m s (show (if wt then 0 else 1) ≤ B by split <;> omega)
  have he : partialValue wt v k 0 = (if wt then 0 else 1) := by simp [partialValue,pick_zero]
  have K := fold_ok H A (result_le H) (partialValue wt v k) he
    (fun i hi => advance_ok wt h hi hd rfl hs hk rfl (hb.powers i hi))
  unfold partialValue at K
  rw [last_pick h.pos] at K
  apply K.mono
  unfold decodeTime
  have := Nat.mul_le_mul_right (50+6*U) hb.axes
  nlinarith only [this]

def query (wt : Bool) (e g : Expr) := Expr.call [e,g] (decodeValue wt)

theorem query_ok (h : Page n v D B m) (hb : Budget v L U) (wt : Bool)
    (hk : Runs m s B t k e) (hd : Runs m s B r D g) :
    Runs m s B (t+r+2+decodeTime L U)
      (if wt then cardFactors (value (axes v) k) else value (axes v) k) (query wt e g) := by
  have T := decode_ok (s:=frame s [k,D]) h hb wt rfl rfl (result_le hk)
  exact (Expr.call_ok (.cons hk (.cons hd .nil)) T).mono (by omega)

theorem direct_time (n : ℕ) : directTime n ≤ 129*H n^2 := by
  have := height_pos n
  unfold directTime decodeTime
  nlinarith

end BSV2.RAM.Packets
