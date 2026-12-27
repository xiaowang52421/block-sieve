import BSV2.RAMRunRows

/-! The outer loop tests the already computed prime table. In particular,
it does not iterate a logical set of primes at unit cost. -/
namespace BSV2.RAM.Sieve
open Expr Boundary Finset
variable {n lo hi d B r t : ℕ} {m s : Mem} {c : Cmd}

def checkPrime (c : Cmd) : Cmd :=
  .save (nextE 0) (.branch (inspect 2 0) (onePrime c) .skip)
def traverse (c : Cmd) : Cmd := .repeatN (reg 1) (checkPrime c)
def perCandidate (t n lo hi r : ℕ) :=
  16 + if (r+1).Prime then chargePrime t n lo hi (r+1) else 0

def ByPrime (c : Cmd) (s : Mem) (t n lo hi d B : ℕ) (P : ℕ → Mem → Prop) :=
  ∀ r < n.sqrt, ∀ m, P r m → Primes m d n.sqrt ∧
    (¬(r+1).Prime → P (r+1) m) ∧
    ((r+1).Prime → ∃ A : ℕ → Mem → Prop, A 0 m ∧
      (∀ v, A (powers n (r+1)) v → P (r+1) v) ∧
      ∀ g < powers n (r+1), ∀ v, A g v →
        ∃ Q : ℕ → Mem → Prop, Q 0 v ∧
          SinglePower c (segmentRegs s n lo hi d) t n lo hi r g B Q ∧
          ∀ w, Q (visits lo hi (capped n (r+1) (g+1))) w → A (g+1) w)

theorem check_prime_ok (h : Segment n lo hi d B) (hr : r < n.sqrt)
    {P : ℕ → Mem → Prop} (hp : P r m) (hc : ByPrime c s t n lo hi d B P) :
    ∃ w, Cmd.Runs m (push (segmentRegs s n lo hi d) r) B (perCandidate t n lo hi r) w
      (checkPrime c) ∧ P (r+1) w := by
  obtain ⟨hf,hn,hp'⟩ := hc r hr m hp
  let u := segmentRegs s n lo hi d
  let v := push u r
  let q := primeRegs u r
  have hb := h.bitmap
  have x := slot_ok m 0 (s:=v) (x:=r) rfl (by omega : r ≤ B)
  have y := add_ok x (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
  have z := primes_ok (s:=q) (i:=2) (k:=0) (p:=r+1) hf hb rfl rfl hr
  unfold perCandidate
  by_cases hrp : (r+1).Prime
  · obtain ⟨A,ha,hl,hs⟩ := hp' hrp
    obtain ⟨w,hw,hf'⟩ := one_prime_ok h hr A ha hs
    rw [ite_eq_left hrp] at z ⊢
    exact ⟨w,(Cmd.save_ok y (Cmd.yes_ok z (by decide) hw .skip)).mono (by omega),hl w hf'⟩
  · rw [ite_eq_right hrp] at z ⊢
    have e : Cmd.Runs m q B 1 m .skip := Trace.good_pay _ (Nat.zero_le B) _
    exact ⟨m,Cmd.save_ok y (Cmd.no_ok z (onePrime c) e),hn hrp⟩

def traverseCost (t n lo hi : ℕ) := 3+459*n.sqrt+allHits lo hi n*(t+13)

theorem traverse_time (t lo hi : ℕ) (hh : 2048 ≤ H n) :
    1+(2+∑ r ∈ range n.sqrt, (perCandidate t n lo hi r+3)) ≤ traverseCost t n lo hi := by
  unfold perCandidate traverseCost
  rw [sum_add_distrib,sum_add_distrib,primes_sum _ (chargePrime t n lo hi)]
  simp only [chargePrime,sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_range,
    smul_eq_mul,allHits]
  nlinarith only [square_budget hh,prime_count_le n.sqrt]

theorem traverse_ok (h : Segment n lo hi d B) (hh : 2048 ≤ H n)
    (P : ℕ → Mem → Prop) (hz : P 0 m) (hc : ByPrime c s t n lo hi d B P) :
    ∃ w, Cmd.Runs m (segmentRegs s n lo hi d) B (traverseCost t n lo hi) w (traverse c) ∧
      P n.sqrt w := by
  have h1 := h.bitmap
  have x := slot_ok m 1 (s:=segmentRegs s n lo hi d) (x:=n.sqrt) rfl (by omega : n.sqrt ≤ B)
  obtain ⟨w,hw,hp⟩ := Cmd.repeat_inv x P (perCandidate t n lo hi) hz
    (fun _ hr _ hv => check_prime_ok h hr hv hc)
  exact ⟨w,hw.mono (traverse_time t lo hi hh),hp⟩

theorem both_traversals (t : ℕ) {W : ℕ} (hw : n.sqrt ≤ W) (hh : 2048 ≤ H n) :
    traverseCost t n (n-W) n + traverseCost t n 0 n.sqrt ≤
      6+918*n.sqrt+21*W*ell n*(t+13) := by
  have h := Nat.mul_le_mul_right (t+13) (hits_le hw hh)
  unfold traverseCost
  rw [Nat.add_mul] at h
  omega

end BSV2.RAM.Sieve
