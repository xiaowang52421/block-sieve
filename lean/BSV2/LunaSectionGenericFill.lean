import BSV2.LunaSectionGenericBounds
import BSV2.ShearSound

/-! Fill and replay a bank at a supplied width. The bounds do not refer
to the sieve's padding or its particular choice of width. -/
namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open RAM RAM.Tape RAM.Planes Tensor
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {N H g t B k L d : ℕ} {m : Mem} {x : BoolGrid k → V b L}

theorem generic_fill (s m : Mem) (hv : U.factor ≤ H) (hg : g ≤ 2*H)
    (hp : 2^g ≤ N) (hb : (t+N+H+2)^(24*U.degree+32) ≤ B) :
    ∃ w, Cmd.Runs m (inputs s t U.factor g U.tag) B (N*(H+2)^(2*U.degree+24))
        w U.fill ∧ Keeps t (U.bankWords g) m w ∧ U.Pages t g w := by
  have h := generic_bounds (v:=U.factor) (d:=U.degree) (t:=t) hv hg hp
  have ht : t+U.bankWords g ≤ B := h.2.2.1.trans hb
  have hw : ceiling t U.factor g U.degree ≤ B := h.2.2.2.trans hb
  obtain ⟨w,hc,hk,hs⟩ := U.fill_ok s m ht hw
  exact ⟨w,hc.mono h.1,hk,hs⟩

theorem generic_replay (s : Mem) (hr : (U.plan t g).ready m)
    (hk : k ≤ (U.plan t g).cap) (hs : RAM.Planes.Space b L B) (hB : 2 ≤ B)
    (ht : (U.plan t g).stop ≤ d) (hd : d+(U.plan t g).area k ≤ B)
    (hx : Loaded (cubeCode k) m d x) :
    ∃ w r, Cmd.Runs m (runRegs s (U.plan t g).base k L d) B
        ((U.plan t g).time k) w (U.plan t g).driver.code ∧
      Keeps d ((U.plan t g).area k) m w ∧ (U.plan t g).ready w ∧
      Expr.Runs w (runRegs s (U.plan t g).base k L d) B 114 r
        (U.plan t g).driver.result ∧
      d ≤ r ∧ r+2^k ≤ d+(U.plan t g).area k ∧ Loaded (cubeCode k) w r (transformed x) := by
  obtain ⟨w,r,hw,hw',he,hl,hu,hx'⟩ := (U.sound t g).run s hr hk hs hB ht hd hx
  exact ⟨w,r,hw,hw',(U.sound t g).stable hr hw' ht,he,hl,hu,hx'⟩

end BSV2.Appendix.Gen.Emit.Bank.UniformShear