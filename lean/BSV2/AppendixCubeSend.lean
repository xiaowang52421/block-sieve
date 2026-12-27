import BSV2.AppendixCubeCall
import BSV2.RAMKernelBound

/-! Direct in-place and out-of-place entry points. Even the last pack
can use an independent number L of live lanes. Width zero is included.
Both bounds include argument evaluation and both data passes. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {o : ℕ} {P : Plan b}
attribute [local instance] part_ne

theorem standard_send [NeZero b] (s : Mem) (p : Bool) (hs : Planes.Space b L B)
    (h₂ : 2 ≤ B) (ha : a+2^k ≤ d) (ho : o+2^k ≤ d)
    (ht : t ≤ o) (hd : d+2^k ≤ B) (hx : Loaded (cubeCode k) m a x) :
    ∃ v w, Cmd.Runs m (sendRegs s d L k t a o p) B ((standard b t k).sendTime k)
        w (simple b).send ∧
      Keeps d (2^k) m v ∧ Keeps o (2^k) v w ∧ Loaded (cubeCode k) w o (turn p x) := by
  obtain ⟨v,w,hw,hf,hg,_,he⟩ := (standard_sound (b:=b) t k).send
    ⟨hs,h₂,le_rfl,ha,ho,ht,hd⟩ s p trivial hx
  exact ⟨v,w,hw,hf,hg,he⟩

theorem standard_cost (b t K k : ℕ) :
    (standard b t K).sendTime k ≤ (opCost b 4 8+223)*(k+1)*2^k := by
  have h : 1 ≤ 2^k := Nat.one_le_two_pow
  have hc := Cube.time_le b k
  simp only [Plan.sendTime,standard]
  nlinarith [Nat.zero_le (k*2^k)]

variable {A : Machines b} {D : Suite A} {q : Part b} {z : BoolGrid k → V (Part.modulus q) L}

theorem Cache.send (h : Cache D n S t m) (s : Mem) (p : Bool) (hk : k ≤ width n S)
    (hs : Planes.Space (Part.modulus q) L B) (h₂ : 2 ≤ B)
    (ha : a+2^k ≤ d) (ho : o+2^k ≤ d) (ht : t+length b n S ≤ o)
    (hd : d+Bank.need k (table D q n k).count ≤ B) (hx : Loaded (cubeCode k) m a z) :
    ∃ v w, Cmd.Runs m (sendRegs s d L k t a o p) B ((optimized D q n S t).sendTime k)
        w (rapid q).send ∧
      Keeps d (Bank.need k (table D q n k).count) m v ∧ Keeps o (2^k) v w ∧
      Cache D n S t w ∧ Loaded (cubeCode k) w o (turn p z) :=
  (optimized_sound D q n S t).send ⟨hs,h₂,hk,ha,ho,ht,hd⟩ s p h hx

theorem Cache.send_cost (h : Cache D n S t m) (q : Part b) (k : ℕ) :
    ((optimized D q n S t).sendTime k:ℝ) ≤
      (479+(ell n:ℝ)*perGate (Part.modulus q))*(2:ℝ)^k*
      ((k:ℝ)+1)^Cost.stageRate (Cost.stage D.registry.spent n) := by
  have ha := (Cost.stage_range (Book.stage (h.pages q))).1
  have hp : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hr := Real.one_le_rpow (by linarith : (1:ℝ) ≤ (k:ℝ)+1)
    (by linarith : 0 ≤ Cost.stageRate (Cost.stage D.registry.spent n))
  have he := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (2:ℝ)^k)
  have hc := h.time_bound q k
  simp only [Plan.sendTime,optimized]
  push_cast
  linarith

end BSV2.Appendix.Gen.Emit.Bank
