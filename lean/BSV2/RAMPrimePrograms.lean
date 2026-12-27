import BSV2.RAMRouteExecution
import BSV2.LunaReachKernels
import BSV2.RAMDenseBound

/-! The three metered, masked row kernels imply the entire prime-power program. The denominator of the provider is also used to choose the resolution. -/
namespace BSV2.RAM.Main
open Job Cost Filter Asymptotics
open Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

theorem staged_of_provider (i : Part b) {F : Provider i.modulus}
    (v : F.Valid) (ha : ∀ᶠ n in atTop, F.alpha n ≤ 1)
    (hd : ∀ᶠ n in atTop, 0 < F.denominator n) : Staged F.denominator i := by
  let : Fact i.val.Prime := ⟨i.prime⟩
  have rows := WideJob.sparseExecution i.val i.exponent b F
  exact ((rows.kernels v ha).program hd).stages

theorem staged_classical (i : Part b) : Staged (fun _ => 4) i := by
  let : NeZero i.modulus := ⟨(Nat.pow_pos i.prime.pos).ne'⟩
  exact staged_of_provider i (F:=Provider.classical i.modulus) (Provider.classical_valid _)
    (Eventually.of_forall fun n => (Provider.classical_alpha _ n).le)
    (Eventually.of_forall fun _ => (by decide : 0<4))

theorem staged_adaptive {A : Machines b} (D : Suite A) (M : ∀ i, Bank.Component A i)
    (i : Part b) : Staged (den D.registry.spent) i :=
  staged_of_provider i (F:=Provider.adaptive D M i) (Provider.adaptive_valid D M i)
    ((Dense.adaptive_power D M i).mono fun _ h => h.1)
    ((adaptive_den D).mono fun _ h => h.1)

end BSV2.RAM.Main
