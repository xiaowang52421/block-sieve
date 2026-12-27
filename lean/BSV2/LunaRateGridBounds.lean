import BSV2.GridRunInput
import BSV2.AppendixScaleFactoryAllowance

/-! Uniform numerical bounds for arbitrary visible inputs. The input's
volume and number of instances remain independent parameters. -/
namespace BSV2.RAM.GridRun
open Cost Filter
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.Appendix.Gen.Emit

variable {p d : ℕ}

structure GridRunBounds (D h : ℕ) (x : Input p d) : Prop where
  cost : (2*x.ticks)*adjustedRate (p^(d+1)) x.U (ell x.n^2) ≤ ell x.n^(D+97)
  floor : 112 ≤ ell x.n^(D+97)
  envelope : Envelope (p^(d+1)) x.G x.F x.N x.U (2*x.ticks) (spanAt x.n)
  volume : x.N*(spanAt x.n)^37*H x.n^h ≤ x.N*x.r
  startup : (setup (p^(d+1)) x.G x.N x.U (2*x.ticks)+116)*H x.n^h ≤ x.N*x.r
  startup_div : setup (p^(d+1)) x.G x.N x.U (2*x.ticks)+116 ≤ x.N*x.r / H x.n^h
  memory : x.N*(spanAt x.n)^4 ≤ x.N*x.r
  data : x.U*x.N ≤ x.N*x.r

theorem gridRunBounds_eventually (p d C D h : ℕ) :
    ∀ᶠ n in atTop, ∀ x : Input p d, x.n = n → x.Size C D →
      0 < x.N → 0 < x.U → GridRunBounds D h x := by
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop
      (max (price (p^(d+1))) (max (38+h) (max 7 D)))),
    H_to_top.eventually (eventually_ge_atTop (100000+BSV2.Appendix.Product.Machine.Scale.Axis.buildRate (p^(d+1)))),
    ell_absorb_nat 1 1] with n he hh hel
  intro x hn hx hN hU
  subst n
  have he' : 38+h ≤ ell x.n := by omega
  have hd : D ≤ ell x.n := by omega
  have h7 : 7 ≤ ell x.n := by omega
  have heH : ell x.n ≤ H x.n := by simpa using hel
  have hH : H x.n ≤ spanAt x.n := by
    simpa using (span_height (m:=x.n) (by omega : 1 ≤ ell x.n))
  have hH2 : H x.n^2 ≤ spanAt x.n := span_height (by omega : 2 ≤ ell x.n)
  have hG : x.G+1 ≤ spanAt x.n := by
    have hg := hx.axes
    nlinarith only [hh,hg,hH2]
  have hsteps : 2*x.ticks ≤ spanAt x.n :=
    (hx.steps.trans (Nat.pow_le_pow_left heH D)).trans (span_height hd)
  have env : Envelope (p^(d+1)) x.G x.F x.N x.U (2*x.ticks) (spanAt x.n) :=
    ⟨by omega,by omega,hG,hx.stride,hN,hU,hx.rank.trans (span_rank h7),hsteps⟩
  have hc := layer_allowance (b:=p^(d+1)) hx.rank
    (show price (p^(d+1)) ≤ ell x.n by omega) hx.steps
  have hpre : (spanAt x.n)^37*H x.n^h ≤ x.r := (span_padding he').trans hx.many
  have hvol : x.N*(spanAt x.n)^37*H x.n^h ≤ x.N*x.r := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hpre
  have hstart : (setup (p^(d+1)) x.G x.N x.U (2*x.ticks)+116)*H x.n^h ≤ x.N*x.r :=
    (Nat.mul_le_mul_right _ env.setup_bound).trans hvol
  have hspan : (spanAt x.n)^37 ≤ x.r :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos x.n))).trans hpre
  have hmem : x.N*(spanAt x.n)^4 ≤ x.N*x.r := by
    have hp : 0 < spanAt x.n := by unfold spanAt; positivity
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hp (by decide : 4 ≤ 37)).trans hspan)
  have hdata : x.U*x.N ≤ x.N*x.r := by
    rw [Nat.mul_comm x.U x.N]
    have hp : 0 < spanAt x.n := by unfold spanAt; positivity
    exact Nat.mul_le_mul_left _ ((env.rank.trans (Nat.le_self_pow (by decide) _)).trans hspan)
  exact ⟨(max_le_iff.mp hc).2,(max_le_iff.mp hc).1,env,hvol,hstart,
    (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos x.n))).mpr hstart,hmem,hdata⟩

theorem Family.gridRunBounds_eventually (b : Family p d) (h : ℕ) :
    ∀ᶠ n in atTop, ∀ x : b.Index, (b.data x).n = n →
      0 < (b.data x).N → GridRunBounds b.D h (b.data x) := by
  filter_upwards [BSV2.RAM.GridRun.gridRunBounds_eventually p d b.C b.D h] with n hn
  intro x hx hN
  exact hn (b.data x) hx (b.size x) hN (b.field.pos x)

end BSV2.RAM.GridRun

