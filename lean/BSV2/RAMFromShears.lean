import BSV2.ShearProvider
import BSV2.LunaReachShearPrep
import BSV2.RAMHeight
import BSV2.LunaSectionShearPrime

/-! A metered shear generator on each prime power suffices. The program constructs and reads the required pages, including the page at width zero. -/
namespace BSV2.RAM.Main
open Job Cost Filter Asymptotics
open Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

attribute [local instance] Bank.part_ne
variable {α : ℝ} {a : ℕ → ℕ} {e : Expr}

def UniformKernels (b : ℕ) (α : ℝ) : Prop :=
  ∀ i : Part b, Nonempty (Bank.UniformShear i.modulus α)

theorem uniform_kernels (b : ℕ) (ha : (1:ℝ)/2 < α) : UniformKernels b α :=
  fun i => Bank.shear_part i ha

theorem program_from_shears (hb : 2 ≤ b) (hu : UniformKernels b α)
    (ha : 0 ≤ α) (hden : Denominator a e)
    (hpay : ∀ᶠ n in atTop, α ≤ Job.alpha a n)
    (hupper : ∀ᶠ n in atTop, Job.alpha a n ≤ 1) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd), TablesWithin b c T q ∧ Budgeted a k T := by
  let : NeZero b := ⟨by omega⟩
  have hp : ∀ᶠ n in atTop, 0 < a n := hden.mono fun _ h => h.1
  have h : ∀ i : Part b, Staged a i := by
    intro i
    obtain ⟨U⟩ := hu i
    have v := U.valid_of_prep a ha hp hpay U.prep U.prep_ok
    exact staged_of_provider i (F:=U.provider a U.prep) v hupper hp
  obtain ⟨d,r,t,p,ht,hp'⟩ := implements h
  obtain ⟨c,T,q,hq,hT⟩ := Recovery.program_of_main hb hden hp' ht
  exact ⟨c,_,T,q,correctWithin_iff_tablesWithin.mp hq,hT⟩

theorem unshifted_program (hb : 2 ≤ b) (hu : UniformKernels b (1/2)) :
    ∃ (c k C : ℕ) (T : ℕ → ℕ) (q : Cmd), TablesWithin b c T q ∧
      ∀ᶠ n in atTop, (T n:ℝ) ≤ (C:ℝ)*(n.sqrt:ℝ)*(ell n:ℝ)^k := by
  have hpay : ∀ᶠ n in atTop, 1/2 ≤ Job.alpha H n :=
    Eventually.of_forall fun _ => le_add_of_nonneg_right (by positivity)
  obtain ⟨c,k,T,q,hq,ht⟩ := program_from_shears hb hu (by norm_num) height_den hpay height_alpha
  obtain ⟨C,hC⟩ := height_time ht
  exact ⟨c,k,C,T,q,hq,hC⟩

end BSV2.RAM.Main
