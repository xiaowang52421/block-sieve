import BSV2.LunaReachListCommandBounds

/-! A fixed zero-start caller for the uniform shear generator. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Expr Tensor RAM.Tape
variable {b : ℕ} [NeZero b] {α : ℝ}

namespace UniformShear
variable (U : UniformShear b α)

def listCommand : Cmd :=
  .seq (.call [.lit U.tag,.reg 0,.lit U.factor,.lit 1] U.body)
    (.store (.lit 0) (.load (op .add (lit 1) (spanExpr (lit U.factor) (reg 0)))))

theorem listCommand_ok :
    ∃ a : ℕ, ∃ q : Cmd, ∀ k : ℕ, ∃ w,
      Cmd.Runs 0 (push 0 k) (2^((k+1)*a)) (2^k*(k+2)^a) w q ∧
      w 0 = (U.table k).count ∧
      ∀ i < 4*(U.table k).count+2^k,
        w (i+1) = datum (digitEquiv b).symm (cubeCode k) (cubeCode k)
          (U.table k) (span U.factor k) i := by
  refine ⟨listExponent U.factor U.degree,U.listCommand,?_⟩
  intro k
  let B := 2^((k+1)*listExponent U.factor U.degree)
  obtain ⟨hs,hp,ht⟩ := listCommand_bounds U.factor U.degree k
  change space U.factor k ≤ B at hs
  change ((1+2)*(U.factor+k+2)*2^k)^U.degree ≤ B at hp
  have hv : U.factor ≤ B := (extra U.factor k).trans
    ((Nat.le_succ _).trans ((page_le U.factor k).trans hs))
  have hk : k ≤ B := ((Nat.le_succ _).trans (span_ge U.factor k).1).trans
    (((span_ge U.factor k).2.trans (Nat.le_succ _)).trans ((page_le U.factor k).trans hs))
  have h1 : 1 ≤ B := by have := space_ge U.factor k; omega
  obtain ⟨w,hw,_,h⟩ := U.generate 1 k 0 (push 0 k)
  have rz := lit_ok (0 : Mem) (push 0 k) (U.small.trans hv)
  have rk := reg_ok (0 : Mem) 0 (s:=push 0 k) hk
  have rv := lit_ok (0 : Mem) (push 0 k) hv
  have r1 := lit_ok (0 : Mem) (push 0 k) h1
  have hc := Cmd.call_ok (.cons rz (.cons rk (.cons rv (.cons r1 .nil))))
    (raisePeak hw hp)
  change Cmd.Runs 0 (push 0 k) B (8+steps U.factor k U.degree) w
    (.call [.lit U.tag,.reg 0,.lit U.factor,.lit 1] U.body) at hc
  have hspan : 1+span U.factor k ≤ B := by
    have := (page_le U.factor k).trans hs
    omega
  have hf : (U.table k).count ≤ B := by
    have hh := h.fit
    have hp' := Nat.one_le_two_pow (n:=k)
    omega
  have rs := spanExpr_ok (lit_ok w (push 0 k) hv)
    (reg_ok w 0 (s:=push 0 k) hk) hs
  have raddr := add_ok (lit_ok w (push 0 k) h1) rs hspan
  have rread := load_ok raddr (show w (1+span U.factor k) ≤ B from
    (le_of_eq h.count).trans hf)
  have hs' := Cmd.store_ok (lit_ok w (push 0 k) (Nat.zero_le B)) rread
  have hrun := Cmd.seq_ok hc hs'
  refine ⟨write w 0 (w (1+span U.factor k)),?_,?_,?_⟩
  · exact hrun.mono (by dsimp [B] at *; omega)
  · simpa [write] using h.count
  · intro i hi
    have hi' : i < span U.factor k + 1 := by have hh := h.fit; omega
    have he := h.cells i hi'
    rw [Nat.add_comm 1 i] at he
    simpa only [write, Nat.succ_ne_zero,ite_false] using he

end UniformShear
end BSV2.Appendix.Gen.Emit.Bank


