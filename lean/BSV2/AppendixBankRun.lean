import BSV2.AppendixBankRead

/-! Reading an installed table and running all packed lanes.
The measured time includes lookup, calls, zero initialization, every
gate, and gathering its outputs. Input and table remain available. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
open RAM.Tape RAM.Planes
variable {S c L : ℕ} {D : Suite A} {x : BoolGrid k → V (Part.modulus q) L}

def run (q : Part b) := fetch q (replay (Part.modulus q))

def runTime (b k N : ℕ) := 58+ticks b k N

theorem Cache.run (h : Cache D n S t m) (s : Mem) (hk : k ≤ width n S)
    (hs : Planes.Space (Part.modulus q) L B) (ht : t+length b n S ≤ d)
    (hd : d+Bank.need k (table D q n k).count ≤ B) (hx : Loaded (cubeCode k) m d x) :
    let P := table D q n k
    ∃ w, Cmd.Runs m (runRegs s t k L d) B (runTime (Part.modulus q) k P.count)
        w (Bank.run q) ∧
      Keeps (d+2^k) (1+P.count+2^k) m w ∧ Cache D n S t w ∧
      Loaded (cubeCode k) w d x ∧
      Loaded (cubeCode k) w (output d k P.count) (transformed x) := by
  have hL := Nat.lt_two_pow_self.le.trans hs.span
  have hb := (Nat.le_add_right ..).trans hd
  have he := h.entry s q (ht.trans hb) hk hL hb
  obtain ⟨w,hc,hk',_,ho⟩ := Book.execute (h.pages q)
    (cacheRegs s t k L d (ell n) (width n S)) hk hs ((base_end n S t q).trans ht) hd hx
  refine ⟨w,he.run hc,hk',Cache.left D h hk' (ht.trans (Nat.le_add_right ..)),?_,ho⟩
  intro i
  rw [hk' _ (Or.inl (Nat.add_lt_add_left (Fin.isLt _) _))]
  exact hx i

theorem Cache.fixedSpace (h : Cache D n S t m) (q : Part b) (hk : k ≤ width n S) :
    Bank.need k (table D q n k).count ≤ 3*wordsUsed n S := by
  have hp := Book.atWidth (h.pages q) k hk
  have hl : space (ell n) k ≤ wordsUsed n S :=
    (space_mono _ hk).trans (room_size ..).1
  exact (need_le (Stored.fit hp)).trans
    (Nat.mul_le_mul_left _ ((page_le ..).trans hl))

def fastTime (D : Suite A) (q : Part b) (n k : ℕ) :=
  runTime (Part.modulus q) k (table D q n k).count

theorem runtime_bound {α : ℝ} (b k N v : ℕ) (ha : 0 ≤ α)
    (h : (N:ℝ) ≤ v*(2:ℝ)^k*((k:ℝ)+1)^α) :
    (runTime b k N:ℝ) ≤ (285+(v:ℝ)*perGate b)*(2:ℝ)^k*((k:ℝ)+1)^α := by
  have hp : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hr := Real.one_le_rpow (by linarith : (1:ℝ) ≤ (k:ℝ)+1) ha
  have hu := one_le_mul_of_one_le_of_one_le hp hr
  have hd := duration_estimate b k N v ha h
  unfold runTime ticks
  push_cast
  linarith

theorem Cache.time_bound (h : Cache D n S t m) (q : Part b) (k : ℕ) :
    (fastTime D q n k:ℝ) ≤ (285+(ell n:ℝ)*perGate (Part.modulus q))*(2:ℝ)^k*
      ((k:ℝ)+1)^Cost.stageRate (Cost.stage D.registry.spent n) := by
  have hp := h.pages q
  have ha := (Cost.stage_range (Book.stage hp)).1
  exact runtime_bound _ _ _ _ (by linarith) (Book.count hp k)

end BSV2.Appendix.Gen.Emit.Bank
