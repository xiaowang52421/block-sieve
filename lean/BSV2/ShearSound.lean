import BSV2.ShearDriver
import BSV2.LunaSelectShearExecute

/-! The width cap is read from memory. Both the tape and the destination are bounded in the caller's address space. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape RAM.Planes Cost Filter
variable {b : ℕ} [NeZero b] {α : ℝ} {t v K k a B L d n S : ℕ} {m s w : Mem}

namespace UniformShear
variable (U : UniformShear b α)

theorem sound (t K : ℕ) : (U.plan t K).Sound := by
  refine ⟨fun h e l => Ready.left h e l, Nat.le_add_right .., ?_, ?_⟩
  · intro k
    have : 1 ≤ 2^k := Nat.one_le_two_pow
    show 2^k ≤ need k (U.table k).count
    unfold need
    omega
  intro m s B L k d x hp hk hs _ ht hd hx
  change U.Ready t K m at hp
  change k ≤ K at hk
  change t+(1+U.bankWords K) ≤ d at ht
  change d+need k (U.table k).count ≤ B at hd
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  have hl : t+1+size U.factor K ≤ d := by unfold bankWords at ht; omega
  have hB := (Nat.le_add_right _ _).trans hd
  have hL := Nat.lt_two_pow_self.le.trans hs.span
  let u := runRegs s t k L d
  obtain ⟨w,hw,hf,hc,ho⟩ := hp.2.execute u hk hs hl hd hx
  have hp' := hp.left hf (ht.trans (Nat.le_add_right ..))
  have args₁ := U.ports_ok s hp (hl.trans hB) hk hL hB
  have args₂ := U.ports_ok s hp' (hl.trans hB) hk hL hB
  have run := Cmd.call_ok args₁ hw
  have endB : endAt d (2^k) (U.table k).count ≤ B := by
    unfold endAt
    unfold need at hd
    omega
  have expr := applyExpr_ok args₂ (hc.result u L hk (hl.trans hB) endB)
  refine ⟨w,output d k (U.table k).count,run.mono ?_,hf.subset (Nat.le_add_right ..) ?_,
    expr.mono (by decide),?_,?_,ho⟩
  · change 15+ticks b k (U.table k).count ≤ 58+ticks b k (U.table k).count
    omega
  · change _ ≤ d+need k (U.table k).count
    unfold need
    omega
  · unfold output endAt
    omega
  · change _ ≤ d+need k (U.table k).count
    unfold need output endAt
    omega

theorem capacity (h : U.Ready t K m) {N : ℕ} (hN : Nat.log 2 N ≤ K) :
    Grid.Clock.capacity (U.plan t K) N (3*size U.factor K) := by
  intro l hl
  have h₁ := (Nat.le_log_of_pow_le (by decide : 1<2) hl).trans hN
  exact ⟨h₁,(need_le (h.2 l h₁).fit).trans
    (Nat.mul_le_mul_left _ ((page_le ..).trans ((space_mono _ h₁).trans (room_size ..).1)))⟩

end UniformShear

end BSV2.Appendix.Gen.Emit.Bank
