import BSV2.AppendixCubeRows

/-! All M rows, including M=0 and zero-width rows. The precise
write-footprint statement preserves even unused gaps in the layout. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {P : Plan b} {M r : ℕ}
variable {o : ℕ} {p : Bool} {z : Fin M → BoolGrid k → V b L}

def Protect (d room o length : ℕ) (m w : Mem) :=
  ∀ i, (i<d ∨ d+room ≤ i) → (i<o ∨ o+length ≤ i) → w i = m i

theorem Protect.keeps {room len : ℕ} (h : Protect d room o len m w) (hd : o+len ≤ d) :
    Keeps o (d-o+room) m w := fun i hi => h _ (by omega) (by omega)

theorem Protect.left {room len : ℕ} (h : Protect d room o len m w) (hd : a+2^k ≤ d)
    (ho : a+2^k ≤ o ∨ o+len ≤ a) (hx : Loaded (cubeCode k) m a x) :
    Loaded (cubeCode k) w a x := by
  intro y
  have hi := (cubeCode k y).isLt
  rw [h _ (by omega) (by omega)]
  exact hx y

theorem Frozen.rows (h : Frozen P d (rowJobs a o p z) M m w) :
    Protect d (P.area k) o (M*2^k) m w := by
  intro i hd ho
  apply h
  intro j _
  have hj := row_end j k
  simp only [Job.outside,rowJobs]
  exact ⟨hd,by omega⟩

def Plan.rowTime (P : Plan b) (k M : ℕ) := 3+M*(P.sendTime k+29)

theorem Plan.Sound.rows [NeZero b] (hp : P.Sound) (h : Stripe P B d L k M a o)
    (s : Mem) (p : Bool) (hr : P.ready m) (hx : Rows m a z) :
    ∃ w, Cmd.Runs m (rowRegs s M d L k P.base a o p) B (P.rowTime k M) w P.driver.rows ∧
      Protect d (P.area k) o (M*2^k) m w ∧ P.ready w ∧
      Rows w o (fun i => turn p (z i)) := by
  have hM := (Nat.le_mul_of_pos_right M (Nat.one_le_two_pow (n:=k))).trans
    ((Nat.le_add_left ..).trans (h.src.trans ((Nat.le_add_right ..).trans h.room)))
  obtain ⟨w,hw,hk,hr',ho⟩ := hp.batch (h.schedule p z) rfl hM hr hx
    (h.lookups hp s m p z)
  refine ⟨w,hw.mono ?_,hk.rows,hr',ho⟩
  simp only [batchTime,rowJobs,rowTime,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]
  exact le_of_eq (by ring)

theorem Plan.row_cost {P : Plan b} {C α : ℝ}
    (ha : 0 ≤ α) (hb : ∀ k, (P.sendTime k:ℝ) ≤ C*(2:ℝ)^k*((k:ℝ)+1)^α)
    (k M : ℕ) :
    (P.rowTime k M:ℝ) ≤ 3+(M:ℝ)*(C+29)*(2:ℝ)^k*((k:ℝ)+1)^α := by
  have hp : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hr := Real.one_le_rpow (by linarith : (1:ℝ) ≤ (k:ℝ)+1) ha
  have hz := one_le_mul_of_one_le_of_one_le hp hr
  have hu : (P.sendTime k:ℝ)+29 ≤ (C+29)*(2:ℝ)^k*((k:ℝ)+1)^α := by
    linarith [hb k]
  simp only [rowTime,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) M)]

end BSV2.Appendix.Gen.Emit.Bank
