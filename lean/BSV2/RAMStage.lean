import BSV2.RAMSetup
import BSV2.AppendixUniformSearch

/-! Computing the denominator used by the integer balance. The bounded
stage verifier is the one used to select the shear certificates. -/
namespace BSV2.RAM
open Expr Cost Filter Appendix.Gen

theorem Trace.Good.expand {α : Type} {B B' t : ℕ} {v : α} {x : Trace α}
    (h : Trace.Good B t v x) (hb : B ≤ B') : Trace.Good B' t v x :=
  ⟨h.1,h.2.1,h.2.2.1.trans hb,h.2.2.2⟩

def Denominator (a : ℕ → ℕ) (e : Expr) :=
  ∀ᶠ n in atTop, 0 < a n ∧ ∀ (m s : Mem) (B : ℕ), (n+2)^3 ≤ B →
    Runs m (push s n) B (40*(n.sqrt+1)) (a n) e

theorem fixed_den {d : ℕ} (hd : 0 < d) : Denominator (fun _ => d) (lit d) := by
  filter_upwards [eventually_ge_atTop d] with n hn
  refine ⟨hd,fun m s B hw => ?_⟩
  have := (scale_small hw).2.2
  exact (lit_ok _ _ (by omega : d ≤ B)).mono (by omega)

theorem quarter_den : Denominator (fun _ => 4) (lit 4) := fixed_den (by decide)

theorem poly_absorb {f : ℕ → ℕ} (hf : PolynomialTime f) :
    ∀ᶠ n in atTop, f (ell n) ≤ H n := by
  obtain ⟨d,hd⟩ := hf
  filter_upwards [ell_absorb_nat 1 d,ell_to_top.eventually (eventually_ge_atTop 2)] with n hn h
  exact (hd _ h).trans (by simpa using hn)

variable {b : ℕ} {A : Machines b} (D : Suite A)
def adaptive : Expr :=
  save computeRoot (save computeHeight (save computeEll (op .mul (lit 2) (D.selector 0))))

theorem adaptive_den : Denominator (den D.registry.spent) (adaptive D) := by
  have hr : PolynomialTime room := by
    have t := PolynomialTime.variableTime.add (PolynomialTime.constant 2)
    change PolynomialTime (fun v => (v+2)^2)
    simpa only [sq] using t.mul t
  filter_upwards [completed D.registry.spent,poly_absorb D.polynomial, poly_absorb hr,
    eventually_ge_atTop (1:ℕ),eventually_ge_atTop D.largest] with n hc hf hroom hn hsize
  obtain ⟨hj,hj',_⟩ := hc
  unfold den
  refine ⟨by omega,fun m s B hw => ?_⟩
  let u := push s n
  let v := push u n.sqrt
  let w := push v (H n)
  have h1 := (scale_small hw).2.1
  have h2 := Nat.sqrt_le_self n
  have h3 := height_le hn
  have h4 := ell_le_height n
  have e := D.stage_ok (m:=m) (s:=push w (ell n)) (credit:=0) (n:=n) rfl
  have k := e.expand (show max (room (ell n)) D.largest ≤ B by omega)
  have y := mul_ok (lit_ok _ _ (by omega : 2 ≤ B)) k (by omega)
  have r := root_ok m s (scale_small hw).1
  have a := height_ok m u hn hw
  have l := ell_ok m v hn hw
  exact (save_ok r (save_ok a (save_ok l y))).mono (by omega)

end BSV2.RAM
