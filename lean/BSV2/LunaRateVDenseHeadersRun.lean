import BSV2.LunaRateVDenseHeadersBudget
import BSV2.LunaReachShearFill
import BSV2.RAMInvariant

/-! The same bank fill, charged by the width visited instead of its maximum. -/
namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear

open RAM Tensor Expr Finset
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {t K k B : ℕ} {s m w : Mem}

theorem step_sharp (s m : Mem) (hk : k ≤ K) (hb : t+U.bankWords K ≤ B)
    (hw : ceiling t U.factor K U.degree ≤ B) :
    ∃ w, Cmd.Runs m (push (inputs s t U.factor K U.tag) k) B
      (steps U.factor k U.degree+38) w U.step ∧
      Keeps (address t U.factor K k) (steps U.factor k U.degree) m w ∧ U.Present t K k w := by
  have hb' : t+size U.factor K ≤ B := by unfold bankWords at hb; omega
  have hi := (interval t U.factor hk).2
  have ha : address t U.factor K k ≤ t+size U.factor K := (Nat.le_add_right ..).trans hi
  have hx : (((address t U.factor K k+2)*(U.factor+k+2)*2^k)^U.degree) ≤ B := by
    refine le_trans ?_ hw
    unfold ceiling
    gcongr
  let q := push (inputs s t U.factor K U.tag) k
  have hl := (room_size U.factor K).2.2
  have hv := credit_le U.factor K
  have ra := RAM.Expr.slot_ok (s:=q) m 4 (x:=t) rfl (show t ≤ B by omega)
  have rv := RAM.Expr.slot_ok (s:=q) m 3 (x:=U.factor) rfl (show U.factor ≤ B by omega)
  have rK := RAM.Expr.slot_ok (s:=q) m 2 (x:=K) rfl (show K ≤ B by omega)
  have rk := RAM.Expr.slot_ok (s:=q) m 0 (x:=k) rfl (show k ≤ B by omega)
  have rz := RAM.Expr.slot_ok (s:=q) m 1 (x:=U.tag) rfl (show U.tag ≤ B by have := U.small; omega)
  have r := addressExpr_ok ra rv rK rk hk hb'
  obtain ⟨w,hc,he,hp⟩ := U.generate (address t U.factor K k) k m q
  have e := Cmd.call_ok (.cons rz (.cons rk (.cons rv (.cons r .nil)))) (raisePeak hc hx)
  exact ⟨w,e.mono (by omega),he,hp⟩

def sharpDuration (K : ℕ) := 5 + ∑ k ∈ range (K+1), (steps U.factor k U.degree+41)

theorem fill_sharp (s m : Mem) (hb : t+U.bankWords K ≤ B)
    (hw : ceiling t U.factor K U.degree ≤ B) :
    ∃ w, Cmd.Runs m (inputs s t U.factor K U.tag) B (U.sharpDuration K) w U.fill ∧
      Keeps t (U.bankWords K) m w ∧ U.Pages t K w := by
  let I := fun i w => Keeps t (U.bankWords K) m w ∧ ∀ k < i, U.Present t K k w
  have hs : t + size U.factor K ≤ B := by unfold bankWords at hb; omega
  have h := (room_size U.factor K).2.2
  have rk := RAM.Expr.slot_ok (s:=inputs s t U.factor K U.tag) m 1 (x:=K) rfl (show K ≤ B by omega)
  have r := RAM.Expr.add_ok rk (RAM.Expr.lit_ok m _ (show 1 ≤ B by omega)) (by omega)
  have hz : I 0 m := ⟨Keeps.refl _ _ _,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨w,hc,he,hf⟩ := Cmd.repeat_inv
    (T:=fun i => steps U.factor i U.degree+38) (c:=U.step) r I hz
    (fun i hi u hu => by
      have hi' := Nat.le_of_lt_succ hi
      obtain ⟨v,h₁,h₂,h₃⟩ := U.step_sharp s u hi' hb hw
      have h₄ := (interval t U.factor hi').1
      refine ⟨v,h₁,hu.1.trans (h₂.subset h₄ (U.scratch_le hi')),?_⟩
      intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h'|rfl
      · exact (hu.2 k h').left h₂ (earlier t U.factor h' hi')
      · exact h₃)
  have hsum : (∑ i ∈ range (K+1), (steps U.factor i U.degree+38+3)) =
      ∑ i ∈ range (K+1), (steps U.factor i U.degree+41) := by
    apply sum_congr rfl
    intro i hi
    omega
  exact ⟨w,hc.mono (by unfold sharpDuration; rw [hsum]; omega),he,
    fun k hk => hf k (Nat.lt_succ_of_le hk)⟩

theorem sharpDuration_le (K V g : ℕ) (hK : K = denseK g V) (hV : 0 < V) :
    U.sharpDuration K ≤ 5+84*V*((U.factor+1)*(g+2))^U.degree := by
  subst K
  exact dense_steps_overhead _ _ _ _ hV

end BSV2.Appendix.Gen.Emit.Bank.UniformShear

