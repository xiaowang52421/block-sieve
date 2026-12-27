import BSV2.RAMHitCount

/-! Nested prime and prime-power iteration. The client must supply
inductive invariants for each level, and code for a single hit. -/
namespace BSV2.RAM.Sieve
open Expr Boundary Finset
variable {n lo hi d B r g t : ℕ} {m s : Mem} {c : Cmd}

structure Segment (n lo hi d B : ℕ) : Prop where
  positive : 0 < n
  low : lo ≤ hi
  high : hi ≤ n
  bitmap : d+(n.sqrt+1) ≤ B
  word : (n+2)^3 ≤ B

def segmentRegs (s : Mem) (n lo hi d : ℕ) :=
  push (push (push (push (push (push s hi) lo) n) (H n)) n.sqrt) d
def primeRegs (s : Mem) (r : ℕ) := push (push s r) (r+1)
def powerRegs (s : Mem) (n r g : ℕ) :=
  push (push (push (primeRegs s r) g) (g+1)) (capped n (r+1) (g+1))
def hitRegs (s : Mem) (n r g i v : ℕ) := push (push (powerRegs s n r g) i) v

def onePower (c : Cmd) : Cmd := .save (nextE 0) (.save (powerE 7 2 0) (walk 9 10 0 c))
def onePrime (c : Cmd) : Cmd := .repeatN (boundE 0 3 4) (onePower c)
def chargePower (t n lo hi p g : ℕ) :=
  19+11*powers n p+visits lo hi (capped n p (g+1))*(t+13)
def chargePrime (t n lo hi p : ℕ) :=
  11+33*(powers n p)^2+hits lo hi n p*(t+13)

def SinglePower (c : Cmd) (s : Mem) (t n lo hi r g : ℕ) (B : ℕ)
    (P : ℕ → Mem → Prop) :=
  ∀ i < visits lo hi (capped n (r+1) (g+1)), ∀ v, P i v →
    ∃ w, Cmd.Runs v
      (hitRegs s n r g i (atVisit lo (capped n (r+1) (g+1)) i)) B t w c ∧ P (i+1) w

theorem enough_room (h : Segment n lo hi d B) (p : ℕ) : powers n p ≤ B := by
  have := height_le h.positive
  have := (scale_small h.word).2.1
  have := Nat.sqrt_le_self n
  unfold powers
  split <;> omega

theorem one_power_ok (h : Segment n lo hi d B) (hr : r < n.sqrt)
    (hg : g < powers n (r+1)) (P : ℕ → Mem → Prop) (hz : P 0 m)
    (hc : SinglePower c (segmentRegs s n lo hi d) t n lo hi r g B P) :
    ∃ w, Cmd.Runs m (push (primeRegs (segmentRegs s n lo hi d) r) g) B
      (chargePower t n lo hi (r+1) g) w (onePower c) ∧
      P (visits lo hi (capped n (r+1) (g+1))) w := by
  let u := segmentRegs s n lo hi d
  let q := push (primeRegs u r) g
  let v := push q (g+1)
  let z := powerRegs u n r g
  let D := capped n (r+1) (g+1)
  have hb := enough_room h (r+1)
  have hn := (scale_small h.word).2.2
  have x := slot_ok m 0 (s:=q) (x:=g) rfl (show g ≤ B by omega)
  have y := add_ok x (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
  have e := power_ok m (s:=v) (n:=n) (p:=r+1) (a:=g+1) (i:=7) (j:=2) (l:=0)
    rfl rfl rfl (Nat.succ_pos _) (hr.trans_le (Nat.sqrt_le_self n)) (by omega) h.word
  have hd : 0 < D := capped_pos (Nat.succ_pos r)
  have hu := h.high.trans (show n ≤ B by omega)
  obtain ⟨w,hw,hp⟩ := walk_ok (s:=z) (lo:=lo) (hi:=hi) (j:=9) (k:=10) (l:=0) (d:=D) (c:=c) (t:=t)
    rfl rfl rfl (h.low.trans hu) hu (result_le e) hd P hz hc
  exact ⟨w,(Cmd.save_ok y (Cmd.save_ok e hw)).mono (by unfold chargePower D; omega),hp⟩

theorem accumulated (t n lo hi p : ℕ) :
    9+(2+∑ g ∈ range (powers n p), (chargePower t n lo hi p g+3)) ≤
      chargePrime t n lo hi p := by
  simp only [chargePower,chargePrime,hits,sum_add_distrib,← sum_mul,sum_const,card_range,
    smul_eq_mul]
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) (powers n p)]

theorem one_prime_ok (h : Segment n lo hi d B) (hr : r < n.sqrt)
    (P : ℕ → Mem → Prop) (hz : P 0 m)
    (step : ∀ g < powers n (r+1), ∀ v, P g v →
      ∃ Q : ℕ → Mem → Prop, Q 0 v ∧ SinglePower c (segmentRegs s n lo hi d) t n lo hi r g B Q ∧
        ∀ w, Q (visits lo hi (capped n (r+1) (g+1))) w → P (g+1) w) :
    ∃ w, Cmd.Runs m (primeRegs (segmentRegs s n lo hi d) r) B
      (chargePrime t n lo hi (r+1)) w (onePrime c) ∧ P (powers n (r+1)) w := by
  let u := primeRegs (segmentRegs s n lo hi d) r
  have a := bound_ok (s:=u) (i:=0) (j:=3) (l:=4) (p:=r+1) m rfl rfl rfl
    h.positive hr h.word
  have hs (g : ℕ) (hg : g < powers n (r+1)) (v : Mem) (hv : P g v) :
      ∃ w, Cmd.Runs v (push u g) B (chargePower t n lo hi (r+1) g) w (onePower c) ∧
        P (g+1) w := by
    obtain ⟨Q,hq,he,hf⟩ := step g hg v hv
    obtain ⟨w,hw,hw'⟩ := one_power_ok h hr hg Q hq he
    exact ⟨w,hw,hf _ hw'⟩
  obtain ⟨w,hw,hp⟩ := Cmd.repeat_inv a P _ hz hs
  exact ⟨w,hw.mono (accumulated ..),hp⟩

end BSV2.RAM.Sieve
